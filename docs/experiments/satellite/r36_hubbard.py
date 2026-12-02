"""R36: diameter D versus Perron-Frobenius eigenvalue lambda of Hubbard-tree transition matrices.

Real superattracting parameters c of period p: the Hubbard tree is the interval [c, c^2+c],
Markov-partitioned by the critical orbit x_0=0, x_1=c, ..., x_{p-1}.  The order of the orbit
points is computed combinatorially from the kneading sequence (unimodal order), and checked
against floating-point orbits of numerically located centers for small p.
"""
import itertools, json, sys
import numpy as np
from collections import deque

def admissible_words(p):
    """Kneading words w (length p-1, letters 0=L, 1=R) with (w C)^inf shift-maximal in the
    unimodal order, i.e. real superattracting parameters of exact period p (MSS)."""
    out = []
    for bits in itertools.product((0, 1), repeat=p - 1):
        seq = list(bits) + [2]  # 2 = C; itinerary of x_1 is seq (periodic)
        if is_max(seq):
            out.append(seq)
    return out

# letter values for comparison: L < C < R ; x<0 is L (f decreasing), x>0 is R (f increasing)
VAL = {0: 0, 2: 1, 1: 2}

def cmp_itin(a, b):
    """Compare two itineraries (lists, periodic extension) in the unimodal order of the
    real line for f(x)=x^2+c (decreasing on L)."""
    n = max(len(a), len(b)) * 4
    flips = 0
    for i in range(n):
        x, y = a[i % len(a)], b[i % len(b)]
        if x != y:
            s = 1 if VAL[x] > VAL[y] else -1
            return s if flips % 2 == 0 else -s
        if x == 2:
            return 0
        if x == 0:
            flips += 1
    return 0

def is_max(seq):
    """Real kneading: the itinerary of the critical value c = x_1 is the minimum of the orbit
    (c is the leftmost point of the tree), so c must be <= every shift in the unimodal order;
    also exclude words with smaller exact period."""
    p = len(seq)
    for k in range(1, p):
        sh = seq[k:] + seq[:k]
        if cmp_itin(sh, seq) < 0:
            return False
    return True

def orbit_order(seq):
    """Positions (ranks) of x_1..x_p (x_p = x_0 = 0) on the line; itinerary of x_i = shift^(i-1)."""
    p = len(seq)
    its = [seq[k:] + seq[:k] for k in range(p)]  # its[k] = itinerary of x_{k+1}
    from functools import cmp_to_key
    idx = sorted(range(p), key=cmp_to_key(lambda i, j: cmp_itin(its[i], its[j])))
    rank = [0] * p
    for r, i in enumerate(idx):
        rank[i] = r
    return rank  # rank[k] = rank of x_{k+1}; x_p=0 has index p-1

def markov_matrix(rank):
    """Intervals between consecutive points; I_j = [pt_j, pt_{j+1}] in rank order.
    f(x_k) = x_{k+1}."""
    p = len(rank)
    inv = [0] * p
    for k, r in enumerate(rank):
        inv[r] = k  # inv[r] = k means x_{k+1} has rank r
    A = np.zeros((p - 1, p - 1), dtype=np.int64)
    for j in range(p - 1):
        a, b = inv[j], inv[j + 1]
        ra, rb = rank[(a + 1) % p], rank[(b + 1) % p]
        lo, hi = min(ra, rb), max(ra, rb)
        A[j, lo:hi] = 1
    return A

def graph_stats(A):
    n = A.shape[0]
    adj = [np.nonzero(A[i])[0] for i in range(n)]
    D = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            for v in adj[u]:
                if dist[v] < 0:
                    dist[v] = dist[u] + 1
                    dq.append(v)
        if min(dist) < 0:
            return None  # not irreducible
        D = max(D, max(dist))
    # power iteration: positive sums only, so tiny components keep full relative accuracy
    Af = A.astype(float)
    v = np.ones(n); w = np.ones(n)
    for _ in range(20000):
        v2 = Af @ v; lam = v2.max(); v2 /= lam
        w2 = Af.T @ w; w2 /= w2.max()
        if np.max(np.abs(v2 - v) / v2) < 1e-13 and np.max(np.abs(w2 - w) / w2) < 1e-13:
            v, w = v2, w2
            break
        v, w = v2, w2
    return D, lam, v.max() / v.min(), w.max() / w.min()

def is_primitive(A):
    """Primitive iff B^N > 0 for N >= Wielandt bound n^2-2n+2; use repeated squaring
    (B irreducible with a positive power stays positive)."""
    n = A.shape[0]
    M = (A > 0).astype(np.int64)
    N = 1
    while N < n * n - 2 * n + 2:
        M = ((M @ M) > 0).astype(np.int64)
        N *= 2
    return bool(M.min() > 0)

def numeric_check(pmax=8):
    """Locate real centers by sign changes of f_c^p(0) and compare the orbit order and the
    matrix with the combinatorial construction."""
    import mpmath as mp
    mp.mp.dps = 60
    ok, tot = 0, 0
    for p in range(3, pmax + 1):
        words = admissible_words(p)
        comb = sorted(tuple(markov_matrix(orbit_order(w)).ravel()) for w in words)
        cs = np.linspace(-2, 0.25, 400001)
        z = np.zeros_like(cs)
        for _ in range(p):
            z = z * z + cs
        idx = np.nonzero(np.sign(z[:-1]) != np.sign(z[1:]))[0]
        roots = []
        for i in idx:
            c = mp.findroot(lambda c: _it(c, p), (mp.mpf(cs[i]), mp.mpf(cs[i + 1])), solver='anderson')
            # exact period p
            per = next(k for k in range(1, p + 1) if abs(_it(c, k)) < mp.mpf(10) ** -30)
            if per == p:
                roots.append(c)
        num = []
        for c in roots:
            xs = [mp.mpf(0)]
            for _ in range(p - 1):
                xs.append(xs[-1] ** 2 + c)
            # rank of x_1..x_p (x_p=0)
            pts = xs[1:] + [xs[0]]
            order = sorted(range(p), key=lambda k: pts[k])
            rank = [0] * p
            for r, k in enumerate(order):
                rank[k] = r
            num.append(tuple(markov_matrix(rank).ravel()))
        num = sorted(num)
        tot += 1
        ok += int(num == comb)
        print(f"p={p}: centers numeric={len(num)} combinatorial={len(comb)} match={num == comb}", flush=True)
    return ok, tot

def _it(c, k):
    z = 0 * c
    for _ in range(k):
        z = z * z + c
    return z

def chain_word(p):
    """Kneading of the real center of period p closest to -2: L R^(p-3) x C, x chosen admissible."""
    for last in (1, 0):
        w = [0] + [1] * (p - 3) + [last] + [2]
        if is_max(w):
            return w
    raise ValueError

if __name__ == "__main__":
    res = {"numeric_check": None, "exhaustive": [], "chain": []}
    ok, tot = numeric_check(9)
    res["numeric_check"] = f"{ok}/{tot} periods: combinatorial matrices equal numerically computed ones"
    for p in range(3, 19):
        best = None
        cnt = 0
        for w in admissible_words(p):
            A = markov_matrix(orbit_order(w))
            st = graph_stats(A)
            if st is None:
                continue
            D, lam, dv, dw = st
            if lam <= 1 + 1e-9 or not is_primitive(A):
                continue
            cnt += 1
            val = D * np.log(lam) / np.log(p)
            if best is None or val > best[0]:
                best = (val, D, lam, dv, "".join("LRC"[x] for x in w))
        res["exhaustive"].append({"p": p, "n_primitive": cnt, "max_DloglamOverLogp": best[0], "D": best[1],
                                  "lambda": best[2], "eigvec_distortion": best[3], "kneading": best[4]})
        print(p, cnt, best, flush=True)
    for p in [5, 10, 20, 40, 80, 160, 320]:
        w = chain_word(p)
        A = markov_matrix(orbit_order(w))
        D, lam, dv, dw = graph_stats(A)
        prim = is_primitive(A)
        res["chain"].append({"p": p, "D": int(D), "lambda": lam, "DloglamOverLogp": D * np.log(lam) / np.log(p),
                             "primitive": prim, "right_eigvec_distortion": dv, "left_eigvec_distortion": dw})
        print("chain", p, D, lam, prim, dv, dw, flush=True)
    json.dump(res, open("r36_results.json", "w"), indent=1, default=float)
