#!/usr/bin/env python3
"""docs/necklace/components.pdf: the objects of the inequality |x - a| <= C |psi'(0)| for different hyperbolic components, one page for each, with their place in M (in Russian).

    python3 scripts/ns_components_figure.py docs/necklace/components.pdf

Computed here: the center a (Newton), the conformal radius r (from the functional of docs/plans/links.md, section 4), the conformal grid (by the multiplier), the copy K (points whose critical orbit makes small returns), and the
largest distance |x - a| in K, from the pixels of the picture: two digits, evidence only; compared with the exact tips (the parameters that correspond to c = -2), the difference is below one percent. The last page compares the components."""
import multiprocessing
import sys

import numpy as np
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.patches import Circle, Rectangle
from scipy import ndimage

from ns_gap_figure import BAD, COPY, INK, MUT, OK, REST, page, plt
from ns_links_figure import MATH, functional, iterate

RGB = plt.matplotlib.colors.to_rgb
# start of Newton's method, period, period of the parent (0: primitive), half size of the picture in units of r, title, a line on the place
LIST = [
    (0, 1, 0, 4.4, "Главная кардиоида, период 1", "Здесь копия K: всё множество M. Самый первый случай, с него всё начинается."),
    (-1, 2, 1, 3.4, "Круг периода 2", "Сателлит: растёт прямо на главной кардиоиде, в точке c = −3/4."),
    (-0.1226 + 0.7449j, 3, 1, 4.2, "«Кролик», период 3", "Сателлит главной кардиоиды с числом вращения 1/3."),
    (0.3795 + 0.3349j, 5, 1, 5.0, "Сателлит периода 5", "Сателлит главной кардиоиды с числом вращения 1/5, рядом с её остриём."),
    (-1.1380 + 0.2403j, 6, 2, 4.4, "Сателлит сателлита, период 6", "Сидит на круге периода 2 с числом вращения 1/3. Это уже второй этаж."),
    (-1.7549, 3, 0, 5.6, "«Самолёт», период 3", "Примитивная: ни на чём не сидит, висит на антенне. Самая крупная примитивная копия."),
    (-0.1565 + 1.0323j, 4, 0, 5.6, "Примитивная, период 4", "Висит на ветке над «кроликом»."),
    (-1.2564 + 0.3803j, 5, 0, 5.6, "Примитивная, период 5", "Висит на ветке над кругом периода 2."),
    (-1.7729, 6, 3, 3.4, "Сателлит внутри примитивной, период 6", "Круг, который сидит на «самолёте»: первый этаж примитивный, второй сателлитный."),
]


def center(a, p):
    a = complex(a)
    for _ in range(60):
        z, d = iterate(a, p)
        a -= z / d
    assert abs(iterate(a, p)[0]) < 1e-10
    return a


def grid(a, p, rho, theta):
    """The inverse of the multiplier map at rho * exp(i theta), by continuation along the rays."""
    out = np.zeros((len(rho), len(theta)), complex)
    for j, th in enumerate(theta):
        c, z, last = a, 0j, 0.0
        for i, q in enumerate(rho):
            for s in np.linspace(last, q, 5)[1:] if q > last else (q,):
                m = s * np.exp(1j * th)
                for _ in range(50):
                    w, wz, wc, l, lz, lc = z, 1, 0, 1, 0, 0
                    for _ in range(p):
                        l, lz, lc = 2 * w * l, 2 * wz * l + 2 * w * lz, 2 * wc * l + 2 * w * lc
                        w, wz, wc = w * w + c, 2 * w * wz, 2 * w * wc + 1
                    f1, f2 = w - z, l - m
                    det = (wz - 1) * lc - wc * lz
                    dz, dc = (f1 * lc - wc * f2) / det, ((wz - 1) * f2 - lz * f1) / det
                    z, c = z - dz, c - dc
                    if abs(dz) + abs(dc) < 1e-14:
                        break
            last = q
            out[i, j] = c
    return out


def escape(c, steps):
    """Distance estimate to M, and the points that stay."""
    z, dz, alive, esc = np.zeros_like(c), np.zeros_like(c), np.ones(c.shape, bool), np.zeros(c.shape, bool)
    with np.errstate(all="ignore"):
        for _ in range(steps):
            dz = np.where(alive, 2 * z * dz + 1, dz)
            z = np.where(alive, z * z + c, z)
            out = alive & (abs(z) > 50)
            esc |= out
            alive &= ~out
        return np.where(esc, abs(z) * np.log(abs(z)) / abs(dz), 0), alive


def orbit(a, n):
    z, out = 0j, []
    for _ in range(n):
        out.append(z)
        z = z * z + a
    return np.array(out)


def parent_point(c, a, P, q):
    """The point near 0 of the cycle of period P at which the q small Julia sets of the satellite copy meet."""
    if P == 1:
        return (1 - np.sqrt(1 - 4 * c)) / 2
    if P == 2:
        s = np.sqrt(-3 - 4 * c)
        z1, z2 = (-1 + s) / 2, (-1 - s) / 2
        return np.where(abs(z1) < abs(z2), z1, z2)
    # Newton from the parameter a, where the point is found between the points of the critical orbit
    guess = orbit(a, P * q)[::P].mean()
    z = guess * np.ones_like(c)
    for _ in range(60):
        w, d = z, np.ones_like(z)
        for _ in range(P):
            w, d = w * w + c, 2 * w * d
        z = z - (w - z) / (d - 1)
    return z


def copy_mask(c, a, p, parent, steps=420):
    """The copy K, and pixels that touch it. Primitive copies: the returns f^(kp)(0) stay near 0. Satellite copies: the points f^(kP)(0), P the period of the parent, go around the common point of the q small Julia sets in the order
    of the center a, that is, each one is in its sector there."""
    if p == 1:
        d, alive = escape(c, steps)
        return d, alive, alive | (d < 2 * abs(c[0, 1] - c[0, 0]))
    P = parent or p
    lam, w = 1, 0
    for _ in range(P - 1):
        w = w * w + a
        lam *= 2 * w
    b = 2.6 / abs(lam)
    if parent:
        q = p // P
        x0 = parent_point(np.array([a]), a, P, q)[0]
        dirs = np.angle((orbit(a, p)[::P] - x0) / (0 - x0))              # the directions of the q small Julia sets
        order = np.sort(dirs)
        x = parent_point(c, a, P, q)
        # not in the parent component: there the orbit goes to the parent cycle
        w, m = x, np.ones_like(x)
        for _ in range(P):
            w, m = w * w + c, 2 * w * m
        outside = abs(m) > 1
    z, dz, alive, esc = np.zeros_like(c), np.zeros_like(c), np.ones(c.shape, bool), np.zeros(c.shape, bool)
    small, seen = np.ones(c.shape, bool), np.zeros(c.shape, int)
    with np.errstate(all="ignore"):
        for k in range(1, steps + 1):
            dz = np.where(alive, 2 * z * dz + 1, dz)
            z = np.where(alive, z * z + c, z)
            out = alive & (abs(z) > 50)
            esc |= out
            alive &= ~out
            if k % P == 0:
                ok = abs(z) < b * (2 if parent else 1)
                if parent:
                    t = np.angle((z - x) / (0 - x))
                    want = dirs[(k // P) % q]
                    gap = abs(np.angle(np.exp(1j * (t[..., None] - order))))
                    ok &= np.isclose(order[gap.argmin(axis=-1)], want)
                small &= ok
                if k % p == 0:
                    seen += small
        d = np.where(esc, abs(z) * np.log(abs(z)) / abs(dz), 0)
    K = (alive & small) | (esc & (seen >= 4))
    return d, alive, K & outside if parent else K


def draw_m(ax, a, half):
    n = 700
    x, y = np.linspace(-2.1, .65, n), np.linspace(-1.25, 1.25, int(n * 2.5 / 2.75))
    d, alive = escape(x[None, :] + 1j * y[:, None], 300)
    img = np.ones(d.shape + (3,))
    img[(d < 2.75 / n * .8) | alive] = RGB(REST)
    ax.imshow(img, extent=[x[0], x[-1], y[0], y[-1]], origin="lower", interpolation="lanczos")
    ax.axis("off")
    if half > .9:
        return
    h = max(half, .035)
    ax.add_patch(Rectangle((a.real - h, a.imag - h), 2 * h, 2 * h, fill=False, ec=BAD, lw=2))
    if h < .1:
        ax.add_patch(Circle((a.real, a.imag), max(3.2 * h, .16), fill=False, ec=BAD, lw=1.4, ls=(0, (4, 3))))


def compute(item):
    """The numbers and the pictures of one page (in its own process)."""
    np.seterr(all="ignore")
    a, p, parent, half, _, _ = item
    a = complex(center(a, p))
    l, der = functional(a, p)
    r = float(1 / (2 * der ** 2 * l))
    n = 800
    shift = -.9 if p == 1 or not parent else 0            # a cardioid with its antenna
    cx = a + shift * r
    s = np.linspace(-half, half, n) * r
    c = cx + s[None, :] + 1j * s[:, None]
    d, alive, K = copy_mask(c, a, p, parent)
    px = 2 * half * r / n
    # the copy is connected: the piece with the center, gaps of two pixels closed
    lab, _ = ndimage.label(ndimage.binary_dilation(K & ((d < px * 1.2) | alive), np.ones((3, 3))), np.ones((3, 3)))
    K &= lab == lab[n // 2, int(np.abs(s + (cx - a).real).argmin())]
    img = np.ones(c.shape + (3,))
    img[(d < px * .9) | alive] = RGB(REST)
    img[K & ((d < px * 1.2) | alive)] = RGB(COPY)
    on = K & ((d < px * .7) | alive)
    dist = np.where(on, abs(c - a), 0)
    i, j = np.unravel_index(dist.argmax(), dist.shape)
    g = grid(a, p, np.linspace(0, .985, 12), np.linspace(0, 2 * np.pi, 145))
    return a, r, cx, img, (c[i, j] - a) / r, float(dist[i, j] / r), (g - a) / r


def sheet(pdf, item, data):
    _, p, parent, half, title, place = item
    a, r, cx, img, far, R, g = data
    kind = "корневая" if p == 1 else "примитивная" if not parent else f"сателлит, родитель: период {parent}"
    f = page(title, place)
    ax = f.add_axes([.03, .40, .36, .43])
    draw_m(ax, a, half * r)
    f.text(.21, .385, "Место в M (красная рамка: картинка справа)" if half * r < .9 else "Место в M: это и есть всё множество", ha="center", fontsize=11, color=MUT)
    bx = f.add_axes([.41, .235, .57, .61])
    u = lambda w: (w - a) / r
    e = [u(cx).real - half, u(cx).real + half, u(cx).imag - half, u(cx).imag + half]
    bx.imshow(img, extent=e, origin="lower", interpolation="lanczos")
    bx.fill(g[-1].real, g[-1].imag, color=OK, zorder=2)
    for k in range(2, 12, 3):
        bx.plot(g[k].real, g[k].imag, color="white", lw=.9, zorder=3)
    for k in range(0, 144, 12):
        bx.plot(g[:, k].real, g[:, k].imag, color="white", lw=.9, zorder=3)
    bx.add_patch(Circle((0, 0), .25, fill=False, ec=INK, lw=1.8, zorder=5))
    bx.plot(0, 0, "o", color=INK, ms=4.5, zorder=6)
    bx.plot([0, far.real], [0, far.imag], color=BAD, lw=2, zorder=5)
    bx.plot(far.real, far.imag, "o", color=BAD, ms=7, zorder=6)
    bx.text(far.real, far.imag + .035 * half * 2, "x", color=BAD, fontsize=15, weight="bold", ha="center")
    bx.axis("off")
    num = lambda v, k=2: f"{v:.{k}f}".replace(".", ",").replace("-", "−")
    sci = lambda v: num(v, 4) if v > 1e-2 else num(v, 6)
    cs = num(a.real, 4) + ("" if abs(a.imag) < 1e-9 else f" + {num(a.imag, 4)}i")
    y = .325
    for k, v, col in (("Тип", kind, INK), ("Центр a", cs, INK), ("r = |ψ′(0)|", sci(r), OK), ("наибольшее |x − a|", sci(R * r), BAD)):
        f.text(.05, y, k, fontsize=12, color=MUT, va="center")
        f.text(.215, y, v, fontsize=12, weight="bold", color=col, va="center")
        y -= .047
    f.text(.05, .105, "|x − a|", fontsize=21, weight="bold", color=BAD, va="center")
    f.text(.145, .105, f"≤ {num(R)} ·", fontsize=21, weight="bold", va="center")
    f.text(.27, .105, "|ψ′(0)|", fontsize=21, weight="bold", color=OK, va="center")
    f.text(.42, .105, "Зелёное: H с сеткой, которую ψ переносит из круга. Синее: копия K.\\nЧёрная окружность: круг радиуса r/4. Красное: самая далёкая точка x.".replace("\\n", "\n"), fontsize=11, va="center", linespacing=1.5)
    pdf.savefig(f, dpi=180)
    plt.close(f)
    return title, p, parent, r, R


def summary(pdf, rows):
    f = page("Сравнение: какая постоянная C нужна каждой компоненте", "Отношение самой далёкой точки копии к r. Сами размеры r отличаются в сотни раз, а отношение остаётся между 2 и 4")
    ax = f.add_axes([.36, .20, .58, .60])
    y = np.arange(len(rows))[::-1]
    v = [w[4] for w in rows]
    ax.barh(y, v, height=.55, color=[COPY if w[2] else OK for w in rows])
    for k, w in zip(y, rows):
        ax.text(w[4] + .06, k, f"{w[4]:.2f}".replace(".", ","), va="center", fontsize=12, weight="bold", color=INK)
        ax.text(-.12, k + .13, w[0], va="center", ha="right", fontsize=11.5)
        ax.text(-.12, k - .24, "r = " + f"{w[3]:.6f}".rstrip("0").replace(".", ","), va="center", ha="right", fontsize=10, color=MUT)
    ax.set_xlim(0, max(v) * 1.15)
    ax.set_yticks([])
    ax.set_xticks([])
    for s in ("top", "right", "bottom"):
        ax.spines[s].set_visible(False)
    f.text(.36, .165, "■ примитивные и сама M", color=OK, fontsize=11.5)
    f.text(.60, .165, "■ сателлиты", color=COPY, fontsize=11.5)
    f.text(.05, .085, "Для примитивных копий оценка Ясвала говорит, что эта полоска ограничена одним числом для всех копий сразу.\nЗдесь девять примеров, а не доказательство. Для сателлитов общая оценка другая: размер сравнивается\nс компонентой, на которой копия сидит (ns_links.pdf, страница 4). Числа сверены с точными остриями копий.", fontsize=11, va="center", linespacing=1.5)
    pdf.savefig(f)
    plt.close(f)


if __name__ == "__main__":
    np.seterr(all="ignore")
    with PdfPages(sys.argv[1], metadata={"Title": "Объекты неравенства для разных компонент", "CreationDate": None}) as pdf:
        with multiprocessing.Pool(9) as pool:
            data = pool.map(compute, LIST, chunksize=1)
        rows = [sheet(pdf, w, x) for w, x in zip(LIST, data)]
        summary(pdf, rows)
    for w in rows:
        print(w[1], w[2], f"r = {w[3]:.8f}", f"ratio = {w[4]:.3f}", w[0])
