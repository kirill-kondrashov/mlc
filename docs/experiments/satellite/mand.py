"""Core numerics for quadratic polynomials f_c(z) = z^2 + c: hyperbolic components of satellite
towers (centers, roots, internal rays) and continuation of periodic cycles.
Works with Python complex (double) or mpmath.mpc (arbitrary precision) through the same code.
"""
import cmath, math
import mpmath as mp

class Num:
    """Backend: 'd' (complex128) or 'mp' (mpmath with dps digits)."""
    def __init__(self, kind='d', dps=30):
        self.kind = kind
        if kind == 'mp':
            mp.mp.dps = dps
            self.C = mp.mpc
            self.exp = mp.exp
            self.log = mp.log
            self.abs = lambda x: float(abs(x))
            self.eps = mp.mpf(10) ** (-(dps - 6))
        else:
            self.C = complex
            self.exp = cmath.exp
            self.log = cmath.log
            self.abs = abs
            self.eps = 1e-13

    def e2pi(self, x):
        if self.kind == 'mp':
            return mp.expjpi(2 * mp.mpf(x))
        return cmath.exp(2j * math.pi * x)


def orbit(z, c, k):
    """f^k(z), d/dz, d/dc, d2/dz2, d2/dzdc."""
    w, wz, wc, wzz, wzc = z, 1, 0, 0, 0
    for _ in range(k):
        wzz = 2 * (wz * wz + w * wzz)
        wzc = 2 * (wz * wc + w * wzc)
        wc = 2 * w * wc + 1
        wz = 2 * w * wz
        w = w * w + c
    return w, wz, wc, wzz, wzc


def crit_orbit(c, k):
    w, wc = 0 * c, 0 * c
    for _ in range(k):
        wc = 2 * w * wc + 1
        w = w * w + c
    return w, wc


def newton_center(N, c, k, maxit=80):
    scale = None
    for it in range(maxit):
        w, wc = crit_orbit(c, k)
        if wc == 0:
            return None
        d = w / wc
        c = c - d
        if N.abs(d) < N.eps * max(1.0, N.abs(c)) * 10:
            return c
        if N.abs(c) > 3:
            return None
    return None


def newton_cycle(N, z, c, k, maxit=60):
    for it in range(maxit):
        w, wz, _, _, _ = orbit(z, c, k)
        d = (w - z) / (wz - 1)
        z = z - d
        if N.abs(d) < N.eps * 10:
            return z, wz
    return None, None


def newton_mult(N, z, c, k, lam, maxit=60):
    """Solve f^k(z)=z, (f^k)'(z)=lam."""
    for it in range(maxit):
        w, wz, wc, wzz, wzc = orbit(z, c, k)
        F1, F2 = w - z, wz - lam
        a, b, cc, d = wz - 1, wc, wzz, wzc
        det = a * d - b * cc
        dz = (d * F1 - b * F2) / det
        dc = (-cc * F1 + a * F2) / det
        z, c = z - dz, c - dc
        if N.abs(dz) + N.abs(dc) < N.eps * 10:
            return z, c
    return None, None


def internal_ray(N, center, k, theta, nsteps=64, tmax=1.0):
    """Continue (z,c) with multiplier t*e^{2 pi i theta}, t: 0 -> tmax, from the center."""
    lam0 = N.e2pi(theta)
    z, c = 0 * center, center
    path = [(c, z)]
    for j in range(1, nsteps + 1):
        t = tmax * j / nsteps
        # predictor: tangent
        w, wz, wc, wzz, wzc = orbit(z, c, k)
        a, b, cc, d = wz - 1, wc, wzz, wzc
        det = a * d - b * cc
        dl = lam0 * (tmax / nsteps)
        zp, cp = z + (-b * dl) / det, c + (a * dl) / det
        z2, c2 = newton_mult(N, zp, cp, k, t * lam0)
        if z2 is None:
            raise RuntimeError("internal ray continuation failed")
        z, c = z2, c2
        path.append((c, z))
    return path


def dc_dlambda(N, z, c, k):
    w, wz, wc, wzz, wzc = orbit(z, c, k)
    a, b, cc, d = wz - 1, wc, wzz, wzc
    det = a * d - b * cc
    return a / det  # dc/dlam = a/det (from J^{-1}(0,1))


class Comp:
    def __init__(self, k, center, parent=None, pq=None, root=None, root_z=None, ray_to_center=None):
        self.k, self.center, self.parent, self.pq = k, center, parent, pq
        self.root, self.root_z = root, root_z


def satellite(N, comp, p, q, kappas=(1.0, 0.7, 1.5, 0.5, 2.0, 3.0, 0.35, 4.0, 6.0)):
    """Satellite component of period k*q attached to comp at internal angle p/q.
    Returns (child Comp, internal ray path of comp to the root)."""
    k = comp.k
    path = internal_ray(N, comp.center, k, mp.mpf(p) / q if N.kind == 'mp' else p / q)
    r, zr = path[-1]
    lam0 = N.e2pi(mp.mpf(p) / q if N.kind == 'mp' else p / q)
    dcl = dc_dlambda(N, zr, r, k)
    scale = N.abs(dcl) / q ** 2
    for kap in kappas:
        g = r + dcl * lam0 * kap / q ** 2
        cand = newton_center(N, g, k * q)
        if cand is None:
            continue
        if N.abs(cand - r) > 20 * scale:
            continue
        # verify: continue the period-kq multiplier from the candidate center towards 1
        try:
            p2 = internal_ray(N, cand, k * q, 0, nsteps=48, tmax=0.995)
        except RuntimeError:
            continue
        if N.abs(p2[-1][0] - r) < 0.1 * scale:
            ch = Comp(k * q, cand, comp, (p, q), r, zr)
            ch.scale = scale
            return ch, path
    raise RuntimeError(f"satellite {p}/{q} of period {k} not found")


def segment(a, b, n):
    return [a + (b - a) * (j / n) for j in range(1, n + 1)]


def build_tower(N, steps):
    comps = [Comp(1, N.C(0))]
    rays = []
    for (p, q) in steps:
        ch, path = satellite(N, comps[-1], p, q)
        comps.append(ch)
        rays.append(path)
    return comps, rays


def dividing_multipliers(N, comps, rays, nseg=32):
    """rho_i for i = 1..n: multiplier at the final center of the cycle of period comps[i-1].k
    that is (super)attracting on comps[i-1], continued along internal rays and segments."""
    n = len(comps) - 1
    final = comps[-1].center
    out = []
    for i in range(1, n + 1):
        k = comps[i - 1].k
        # along the internal ray of comps[i-1] the cycle point is known
        c, z = rays[i - 1][-1]
        pts = []
        for j in range(i, n + 1):
            pts += segment(c, comps[j].center, nseg)
            c = comps[j].center
            if j < n:
                for (cc, _) in rays[j][1:]:
                    pts.append(cc)
                c = rays[j][-1][0]
        for cc in pts:
            z2, rho = newton_cycle(N, z, cc, k)
            if z2 is None:
                raise RuntimeError("cycle continuation failed")
            z = z2
        out.append((z, rho))
    return out


def complex_rotation(N, rho, p, q):
    L = N.log(rho)
    a = complex(L / (2j * math.pi)) if N.kind == 'd' else complex(L / (2j * mp.pi))
    a = a.real - math.floor(a.real - p / q + 0.5) + 1j * a.imag
    return a
