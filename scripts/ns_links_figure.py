#!/usr/bin/env python3
"""docs/necklace/links.pdf: the two links of the necklace statement to Jaswal's estimates of the size of the copies (thirteen pages, in Russian).

    python3 scripts/ns_links_figure.py docs/necklace/gap_ratios.json docs/necklace/links.pdf

Page 1: what is left, as one statement (CoreLink in MlcUnconditional/Links.lean). Page 2: which nests need which estimate. Page 3: the estimate for primitive copies. Page 4: the estimate for satellite copies at records.
Pages 5 and 6: the objects of the inequality in dimensions 2 and 3. Page 7: the deepest statement behind the first link (Height.Theorem31 of the external project).
Page 8: commutative diagrams. Pages 9 and 10: the category, Yoneda's lemma, and the comparison with the Grassmannian (Hatcher, Vector Bundles and K-Theory, Theorem 1.16).
Page 11: the linear object, the hyperplane tangent to a hybrid class, and the formula for the conformal radius, checked on the measured copies. Page 12: what was tried for the two links. Page 13: the plan of the long proof.
The first file is measured by scripts/ns_gap_measure.py. The numbers of page 4 are computed here: for the satellites of rotation 1/q of the component of period 2, the distance from the root of the copy to its tip
(the parameter that corresponds to c = -2)."""
import json
import sys

import numpy as np
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.patches import Circle, FancyBboxPatch

from ns_gap_figure import BAD, COPY, INK, MUT, OK, REST, arrow, copy_picture, page, plt

SOFT = {OK: "#e3f3ec", BAD: "#fbe7ea", MUT: "#eef0f4", COPY: "#e6ecf6"}


def box(ax, x, y, w, h, head, body, col):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0,rounding_size=1.1", fc=SOFT[col], ec=col, lw=1.8))
    ax.text(x + 1.4, y + h - 2.6, head, fontsize=12.5, weight="bold", va="center", color=INK if col == MUT else col)
    ax.text(x + 1.4, y + (h - 4.6) / 2 + .4, body, fontsize=11, va="center", linespacing=1.4)


def zeroth(pdf):
    from matplotlib.patches import Ellipse
    f = page("Что осталось доказать: одно утверждение", "Из него следует NS, а с ней и MLC, уже без оценок Ясвала. Проверено в Lean: statement_of_coreLink")
    f.patches.append(FancyBboxPatch((.05, .665), .90, .15, boxstyle="round,pad=0,rounding_size=.012", fc=SOFT[BAD], ec=BAD, lw=2, transform=f.transFigure, figure=f))
    f.text(.07, .782, "Для каждого гнезда ядра K₁ ⊃ K₂ ⊃ K₃ ⊃ …, начиная с некоторого уровня, есть числа κₙ ≥ 0 такие, что", fontsize=12.5, va="center")
    f.text(.07, .715, "κₙ · диаметр(Kₙ₊₁)²  ≤  площадь(Kₙ \\ Kₙ₊₂)", fontsize=20, weight="bold", va="center")
    f.text(.70, .715, "и   Σ κₙ = ∞", fontsize=20, weight="bold", va="center", color=BAD)
    ax = f.add_axes([.04, .10, .50, .53])
    ax.set_xlim(-3.6, 3.6)
    ax.set_ylim(-2.35, 2.35)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.add_patch(Ellipse((0, 0), 6.8, 4.1, fc=SOFT[COPY], ec="none"))
    ax.add_patch(Ellipse((.35, 0), 1.75, 1.05, fc="white", ec="none"))
    for (x, w, h, lw) in ((0, 6.8, 4.1, 2.4), (.2, 3.7, 2.2, 2.4), (.35, 1.75, 1.05, 2.0), (.45, .8, .48, 1.4), (.5, .36, .22, 1)):
        ax.add_patch(Ellipse((x, 0), w, h, fill=False, ec=COPY, lw=lw))
    ax.add_patch(plt.Rectangle((.2 - 1.85, -1.85), 3.7, 3.7, fill=False, ec=BAD, lw=1.8, ls=(0, (5, 3))))
    arrow(ax, (.2 - 1.85, 1.35), (.2 + 1.85, 1.35), BAD, "<|-|>")
    ax.text(.2, 1.5, "диаметр Kₙ₊₁", color=BAD, fontsize=12, ha="center", va="bottom", weight="bold", bbox=dict(fc=SOFT[COPY], ec="none", pad=1))
    ax.text(-2.75, 0, "Kₙ", color=COPY, fontsize=17, weight="bold", ha="center", va="center")
    ax.text(-1.1, 0, "Kₙ₊₁", color=COPY, fontsize=15, weight="bold", ha="center", va="center")
    ax.text(.35, -.75, "Kₙ₊₂", color=COPY, fontsize=12, weight="bold", ha="center", va="center")
    f.text(.29, .085, "Голубое: Kₙ \\ Kₙ₊₂.  Красный квадрат: диаметр Kₙ₊₁ в квадрате.", ha="center", fontsize=11.5, color=MUT)
    x = .57
    f.text(x, .60, "По-русски", fontsize=14, weight="bold")
    f.text(x, .525, "Между соседними этажами есть место: голубая\nплощадь не слишком мала рядом с красным квадратом.\nЗапас κₙ может убывать, скажем, как 1/n.", va="center", linespacing=1.5, fontsize=11.5)
    f.text(x, .43, "Почему этого хватает", fontsize=14, weight="bold", color=OK)
    f.text(x, .345, "Каждая точка плоскости попадает не более чем в две\nголубые области, поэтому сумма их площадей конечна.\nЕсли бы диаметры не стремились к нулю, сумма κₙ\nбыла бы конечна. Противоречие.", va="center", linespacing=1.5, fontsize=11.5)
    f.text(x, .235, "Что остаётся от Курика и после этого", fontsize=14, weight="bold")
    f.text(x, .14, "Классика в его формализации: настройка, выпрямление,\nфибры, жёсткость ограниченных сателлитных гнёзд.\nСовсем без его кода: DetachedLink, то же неравенство\nдля кусков, которые выбираем мы (равносильно MLC).", va="center", linespacing=1.5, fontsize=11.5)
    pdf.savefig(f)
    plt.close(f)


def first(pdf):
    f = page("Где NS ещё держится на оценках Ясвала", "Зелёное доказано без оценок размера. Красное: две связи, которые остались")
    ax = f.add_axes([0, 0, 1, .85])
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 60)
    ax.axis("off")
    box(ax, 30, 47.5, 40, 9.5, "Гнездо копий K₁ ⊃ K₂ ⊃ K₃ ⊃ …", "NS: диаметры стремятся к нулю", COPY)
    box(ax, 4, 30, 42, 11.5, "Вне ядра", "Периоды растут достаточно быстро или есть\nдлинные участки ограниченных периодов", OK)
    box(ax, 54, 30, 42, 11.5, "Ядро", "Периоды растут медленно и длинных\nограниченных участков нет", MUT)
    arrow(ax, (42, 47.2), (27, 41.9), OK)
    arrow(ax, (58, 47.2), (73, 41.9), MUT)
    box(ax, 4, 11, 27, 13.5, "Доказано у нас", "Без оценок размера. Жёсткость\nсателлитных гнёзд\nс ограниченными периодами\nвзята у Курика", OK)
    arrow(ax, (17.5, 29.6), (17.5, 24.9), OK)
    box(ax, 36.5, 11, 28, 13.5, "Связь 1: примитивная", "Примитивных уровней\nбесконечно много", BAD)
    box(ax, 69, 11, 27, 13.5, "Связь 2: сателлитная", "С некоторого места все уровни\nсателлитные, периоды\nне ограничены", BAD)
    arrow(ax, (66, 29.6), (51, 24.9), BAD)
    arrow(ax, (82.5, 29.6), (82.5, 24.9), BAD)
    ax.text(50.5, 7.6, "нужна оценка примитивной копии\n(страница 3)", ha="center", va="center", fontsize=11, color=BAD)
    ax.text(82.5, 7.6, "нужна оценка на рекордах периода\n(страница 4)", ha="center", va="center", fontsize=11, color=BAD)
    ax.text(4, 7.6, "Lean: statement_of_links", ha="left", va="center", fontsize=11, color=MUT, family="DejaVu Sans Mono")
    pdf.savefig(f)
    plt.close(f)


def second(pdf, rows):
    f = page("Связь 1: примитивная копия не намного больше своей компоненты", "Настоящая копия множества Мандельброта, период 3, центр c = −1,7549")
    ax = f.add_axes([.04, .07, .56, .76])
    a, p = -1.7548776662466927, 3
    z, d, lam = 0, 0, 1
    for k in range(p):
        d = 2 * z * d + 1
        z = z * z + a
        lam *= 2 * z if k < p - 1 else 1
    copy_picture(ax, a, p, 1 / abs(2 * lam * d), 6.2)
    ax.add_patch(Circle((0, 0), 5, fill=False, ec=BAD, lw=2.4, ls=(0, (5, 3))))
    arrow(ax, (0, 0), (5 * np.cos(.9), 5 * np.sin(.9)), BAD)
    ax.text(3.55, 3.0, "C · r", color=BAD, fontsize=15, weight="bold")
    q = [r["q"] for r in rows]
    num = lambda v: f"{v:.2f}".replace(".", ",")
    x = .635
    f.text(x, .775, "Оценка Ясвала (теорема 1.1)", color=BAD, fontsize=14, weight="bold")
    f.text(x, .665, "Вся копия (синее) лежит в круге\nрадиуса C · r вокруг центра.\nr: конформный радиус главной\nкомпоненты (зелёное). C одна\nна все примитивные копии.", va="center", linespacing=1.45)
    f.text(x, .535, "Почему этого хватает", color=INK, fontsize=14, weight="bold")
    f.text(x, .435, "Зелёные компоненты не пересекаются,\nих площади стремятся к нулю.\nЗначит, r → 0, а с ним и диаметр\nкопии.", va="center", linespacing=1.45)
    f.text(x, .325, "Что видно в числах", color=INK, fontsize=14, weight="bold")
    f.text(x, .205, f"У {len(rows)} измеренных копий периодов\n{min(r['p'] for r in rows)}–{max(r['p'] for r in rows)} отношение диаметра к r лежит\nмежду {num(min(q))} и {num(max(q))}. Это наблюдение,\nа не доказательство: копий\nбесконечно много.", va="center", linespacing=1.45)
    pdf.savefig(f)
    plt.close(f)


def iterate(c, n):
    z, d = 0, 0
    for _ in range(n):
        d = 2 * z * d + 1
        z = z * z + c
    return z, d


def satellite(q):
    """The satellite of rotation 1/q of the disc |c + 1| < 1/4: its root, and the tip of its copy."""
    t = np.exp(2j * np.pi / q)
    root, p = -1 + t / 4, 2 * q
    c = root + t / 4 * np.sin(np.pi / q) / q ** 2       # near the center
    for _ in range(100):
        z, d = iterate(c, p)
        c -= z / d
    assert abs(iterate(c, p)[0]) < 1e-9 and abs(c - root) < 1.2 / q ** 2, q
    center = c
    # the tip: the critical orbit lands after two returns on the fixed point of the return that is outermost; for a satellite this is a point of the parent cycle, here of period 2
    best = None
    for s in np.linspace(2, 5, 31):
        c = root + s * np.exp(-.17j) * (center - root)
        for _ in range(60):
            (z2, d2), (z3, d3) = iterate(c, 2 * p), iterate(c, 2 * p + 2)
            if d3 == d2 or not np.isfinite(d3 - d2):
                break
            c -= (z3 - z2) / (d3 - d2)
        (z1, _), (z2, _), (z3, _) = iterate(c, p), iterate(c, 2 * p), iterate(c, 2 * p + 2)
        if np.isfinite(z3) and abs(z3 - z2) < 1e-8 and abs(z1 + z2) < 1e-6 and abs(z1 - z2) > 1e-5:
            u = (c - root) / (center - root)
            if 2 < u.real < 6 and abs(u.imag) < 1.2 and (best is None or abs(c - root) < abs(best - root)):
                best = c
    return root, center, best


def third(pdf):
    f = page("Связь 2: на рекорде периода следующая копия мала", "Уровень n = 1: компонента H периода 2 (зелёное) и копии, которые на ней сидят")
    ax = f.add_axes([.035, .25, .43, .585])
    n, half = 1100, .42
    x, y = np.linspace(-half, half, n), np.linspace(-half, half, n)
    c = -1.03 + x[None, :] + 1j * (.06 + y[:, None])
    z, dz, esc, alive = np.zeros_like(c), np.zeros_like(c), np.zeros(c.shape), np.ones(c.shape, bool)
    with np.errstate(all="ignore"):
        for k in range(1, 700):
            dz = np.where(alive, 2 * z * dz + 1, dz)
            z = np.where(alive, z * z + c, z)
            out = alive & (abs(z) > 50)
            esc[out] = k
            alive &= ~out
        dist = np.where(esc > 0, abs(z) * np.log(abs(z)) / abs(dz), 0)
    rgb = lambda s: tuple(int(s[i:i + 2], 16) / 255 for i in (1, 3, 5))
    img = np.ones(c.shape + (3,))
    img[dist < 2 * half / n * .9] = rgb(REST)
    img[abs(c + 1) < .25] = rgb(OK)
    ext = [-1.03 - half, -1.03 + half, .06 - half, .06 + half]
    ax.imshow(img, extent=ext, origin="lower", interpolation="lanczos")
    ax.axis("off")
    ax.text(-1, 0, "H", color="white", fontsize=20, weight="bold", ha="center", va="center")
    data = {q: satellite(q) for q in range(2, 41)}
    miss = [q for q, v in data.items() if v[2] is None]
    print("no tip found for q =", miss)
    for q in (3, 4, 5, 7):
        root, cen, tip = data[q]
        ax.add_patch(Circle((root.real, root.imag), abs(tip - root), fill=False, ec=BAD, lw=1.8, ls=(0, (4, 2))))
        w = root + (root + 1) / .25 * (abs(tip - root) + .025)
        ax.text(w.real, w.imag, f"q = {q}", color=BAD, fontsize=11, ha="right" if w.real < -1 else "left", va="center", weight="bold")
    bx = f.add_axes([.56, .36, .39, .40])
    qs = [q for q in data if q not in miss]
    v = [abs(data[q][2] - data[q][0]) / .25 for q in qs]
    bx.plot(qs, v, "o", color=COPY, ms=6)
    k = v[-1] * qs[-1] ** 2
    bx.plot(qs, [k / q ** 2 for q in qs], color=MUT, lw=1.4)
    bx.set_xscale("log")
    bx.set_yscale("log")
    bx.set_xticks([2, 5, 10, 20, 40], ["2", "5", "10", "20", "40"])
    bx.set_yticks([.01, .1, 1], ["0,01", "0,1", "1"])
    bx.minorticks_off()
    bx.set_xlabel("период q", color=INK)
    bx.set_title("Размер копии, делённый на r(H)", fontsize=12.5, loc="left", color=INK)
    bx.text(12, k / 144 * 1.5, "наклон 1/q²", color=MUT, fontsize=11)
    for s in ("top", "right"):
        bx.spines[s].set_visible(False)
    print("ratios", [(q, round(w, 4)) for q, w in zip(qs, v)][:6], "...", round(k, 2))
    f.text(.05, .225, "Оценка Ясвала (теоремы 1.2 и 1.3)", color=BAD, fontsize=14, weight="bold")
    f.text(.05, .125, "Если q не меньше всех прежних периодов и достаточно велик,\nразмер следующей копии ≤ ε(q) · r(H), где ε(q) → 0 как малая\nстепень q. Рекорды бывают бесконечно часто, если периоды\nне ограничены, и этого хватает для NS.", va="center", linespacing=1.45)
    f.text(.56, .225, "Что видно в числах", fontsize=14, weight="bold")
    f.text(.56, .125, "На этом уровне копии убывают как 1/q², намного\nбыстрее доказанного. Трудность в том, чтобы ε(q) не\nзависело от глубины n: чем глубже, тем сложнее\nгеометрия вокруг H.", va="center", linespacing=1.45)
    pdf.savefig(f)
    plt.close(f)


A3, P3 = -1.7548776662466927, 3


class Capture:
    """Takes the image that copy_picture draws."""
    spines = {}

    def imshow(self, img, **k):
        self.img = img

    def set_xticks(self, *a):
        pass

    set_yticks = set_xticks


def component(rho, theta):
    """The conformal map of the disc onto the main component of period 3, by the multiplier: (psi - a) / r at rho * exp(i theta), on a grid."""
    out = np.zeros((len(rho), len(theta)), complex)
    r = 0.009517757956566217
    for j, th in enumerate(theta):
        c, z = complex(A3), 0j
        for i, q in enumerate(rho):
            m = q * np.exp(1j * th)
            for _ in range(40):
                w, wz, wc, l, lz, lc = z, 1, 0, 1, 0, 0
                for _ in range(P3):
                    l, lz, lc = 2 * w * l, 2 * wz * l + 2 * w * lz, 2 * wc * l + 2 * w * lc
                    w, wz, wc = w * w + c, 2 * w * wz, 2 * w * wc + 1
                f1, f2 = w - z, l - m
                det = (wz - 1) * lc - wc * lz
                dz, dc = (f1 * lc - wc * f2) / det, ((wz - 1) * f2 - lz * f1) / det
                z, c = z - dz, c - dc
                if abs(dz) + abs(dc) < 1e-14:
                    break
            out[i, j] = (c - A3) / r
    return out


def copy_points(half=6.2, n=900):
    cap = Capture()
    copy_picture(cap, A3, P3, 0.009517757956566217, half, n)
    rgb = plt.matplotlib.colors.to_rgb(COPY)
    i, j = np.nonzero(np.all(abs(cap.img - rgb) < 1e-6, axis=2))
    x = np.linspace(-half, half, n)
    cap.img[~np.all(abs(cap.img - rgb) < 1e-6, axis=2)] = 1
    return x[j], x[i], cap.img


def fourth(pdf):
    f = page("Каждый объект неравенства: размерность 2", "Плоскость параметра c. Одна комплексная размерность, две вещественные")
    a1 = f.add_axes([.03, .36, .26, .44])
    a2 = f.add_axes([.42, .27, .55, .575])
    rho = np.linspace(0, .985, 12)
    th = np.linspace(0, 2 * np.pi, 181)
    g = component(rho, th)
    d = rho[:, None] * np.exp(1j * th[None, :])
    kx, ky, img = copy_points()
    a2.imshow(img, extent=[-6.2, 6.2] * 2, origin="lower", interpolation="lanczos")
    a2.fill(g[-1].real, g[-1].imag, color=OK, zorder=2)
    a1.fill(d[-1].real, d[-1].imag, color=OK)
    for ax, w in ((a1, d), (a2, g)):
        for i in range(2, 12, 3):
            ax.plot(w[i].real, w[i].imag, color="white", lw=.9, zorder=3)
        for j in range(0, 180, 15):
            ax.plot(w[:, j].real, w[:, j].imag, color="white", lw=.9, zorder=3)
        ax.set_aspect("equal")
        ax.axis("off")
    a1.plot(0, 0, "o", color=INK, ms=7, zorder=5)
    a1.text(.07, .1, "0", fontsize=14, weight="bold", zorder=5)
    a1.text(0, -1.22, "круг 𝔻 радиуса 1", ha="center", fontsize=12.5, family=["DejaVu Sans", "DejaVu Math TeX Gyre"])
    a2.add_patch(Circle((0, 0), .25, fill=False, ec=INK, lw=2, zorder=5))
    a2.plot(0, 0, "o", color=INK, ms=5, zorder=6)
    a2.annotate("a: центр H", (0, 0), (2.0, 2.45), fontsize=12.5, arrowprops=dict(arrowstyle="-", color=INK), zorder=6)
    a2.annotate("круг радиуса r/4\nвсегда внутри H", (.15, -.2), (2.0, -2.75), fontsize=12.5, arrowprops=dict(arrowstyle="-", color=INK), zorder=6)
    far = np.argmin(kx)
    x0, y0 = kx[far], ky[far]
    a2.plot([x0, 0], [y0, 0], color=BAD, lw=2, zorder=5)
    a2.plot(x0, y0, "o", color=BAD, ms=7, zorder=6)
    a2.text(x0, y0 + .22, "x", color=BAD, fontsize=16, weight="bold", ha="center")
    a2.text(-3.35, -.85, "|x − a|", color=BAD, fontsize=14, weight="bold", ha="center")
    a2.text(-4.5, 2.6, "K: вся копия", color=COPY, fontsize=14, weight="bold")
    a2.text(-4.5, 2.15, "H: компонента", color=OK, fontsize=14, weight="bold")
    a2.set_xlim(-4.6, 4.6)
    a2.set_ylim(-3.25, 3.0)
    over = f.add_axes([0, 0, 1, 1])
    over.set_xlim(0, 1)
    over.set_ylim(0, 1)
    over.axis("off")
    arrow(over, (.31, .58), (.43, .58), INK, lw=2.4)
    over.text(.37, .605, "ψ", fontsize=20, ha="center", weight="bold")
    over.text(.37, .545, "сохраняет углы", fontsize=11, ha="center", color=MUT)
    f.text(.05, .205, "|x − a|", fontsize=23, weight="bold", color=BAD, va="center")
    f.text(.155, .205, "≤", fontsize=23, weight="bold", va="center")
    f.text(.185, .205, "C", fontsize=23, weight="bold", va="center")
    f.text(.215, .205, "·", fontsize=23, weight="bold", va="center")
    f.text(.235, .205, "|ψ′(0)|", fontsize=23, weight="bold", color=OK, va="center")
    f.text(.36, .205, "для каждой точки x копии K", fontsize=14, va="center")
    f.text(.05, .105, "Слева: расстояние от центра\nдо самой далёкой точки копии.", color=BAD, va="center", linespacing=1.45)
    f.text(.36, .105, "C: одно число\nна все копии.", va="center", linespacing=1.45)
    f.text(.55, .105, "r = |ψ′(0)|: во сколько раз ψ растягивает\nсамый маленький кружок в центре круга.", color=OK, va="center", linespacing=1.45)
    pdf.savefig(f, dpi=200)
    plt.close(f)


def fifth(pdf):
    f = page("Каждый объект неравенства: размерность 3", "Высота над точкой компоненты H: конформный радиус H, измеренный из этой точки")
    ax = f.add_axes([.0, .03, .64, .84], projection="3d", computed_zorder=False)
    rho = np.concatenate([np.linspace(0, .9, 24), np.linspace(.92, .997, 12)])
    th = np.linspace(0, 2 * np.pi, 121)
    g = component(rho, th)
    # |psi'| along the rays
    der = np.abs(np.gradient(g, rho, axis=0, edge_order=2))
    der[0] = 1
    h = der * (1 - rho[:, None] ** 2)
    kx, ky, _ = copy_points(n=700)
    ax.scatter(kx, ky, 0 * kx, s=.6, color=COPY, lw=0, alpha=.55, rasterized=True)
    ax.plot_surface(g.real, g.imag, h, color=OK, lw=0, rstride=1, cstride=2, shade=True, rasterized=True, zorder=3)
    u, v = np.linspace(0, 2 * np.pi, 49), np.linspace(0, np.pi / 2, 13)
    ax.plot_wireframe(5 * np.outer(np.cos(u), np.cos(v)), 5 * np.outer(np.sin(u), np.cos(v)), 5 * np.outer(np.ones_like(u), np.sin(v)), rstride=4, cstride=3, color=BAD, lw=.8, alpha=.55)
    ax.plot(5 * np.cos(u), 5 * np.sin(u), 0 * u, color=BAD, lw=2.2)
    ax.plot([0, 0], [0, 0], [0, 5], color=BAD, lw=1.6, ls="--", zorder=2)
    ax.text(.15, 0, 5.15, "C · r", color=BAD, fontsize=14, weight="bold", zorder=6)
    ax.text(.25, 0, 1.25, "r", color=OK, fontsize=17, weight="bold", zorder=6)
    ax.set_box_aspect((1, 1, .55), zoom=1.35)
    ax.set_xlim(-5, 5)
    ax.set_ylim(-5, 5)
    ax.set_zlim(0, 5.5)
    ax.view_init(24, -62)
    ax.axis("off")
    x = .655
    f.text(x, .775, "Зелёный купол", color=OK, fontsize=14, weight="bold")
    f.text(x, .675, "Стоит на компоненте H. Высота над\nцентром равна r, а у края H она\nпадает до нуля. Это геометрия\nЛобачевского на H.", va="center", linespacing=1.45)
    f.text(x, .56, "Синий узор на полу", color=COPY, fontsize=14, weight="bold")
    f.text(x, .48, "Копия K. Она выходит далеко\nза основание купола.", va="center", linespacing=1.45)
    f.text(x, .39, "Красная полусфера", color=BAD, fontsize=14, weight="bold")
    f.text(x, .29, "Радиус в C раз больше высоты купола.\nОценка говорит: копия всегда целиком\nпод ней, и C не зависит от копии.", va="center", linespacing=1.45)
    f.text(x, .14, "Купол и копия посчитаны для настоящей\nкопии периода 3. Число C = 5 взято\nдля рисунка.", va="center", linespacing=1.45, color=MUT, fontsize=11)
    pdf.savefig(f, dpi=200)
    plt.close(f)


def cylinder(ax, x, h, col, ls="-", w=1.0):
    from matplotlib.patches import Ellipse
    if ls == "-":
        ax.add_patch(Ellipse((x, 0), w, .3 * w, fc=col, ec=col, alpha=.30, lw=0))
        ax.fill_between(np.linspace(x - w / 2, x + w / 2, 90), -.15 * w * np.sqrt(1 - np.linspace(-1, 1, 90) ** 2), h - .15 * w * np.sqrt(1 - np.linspace(-1, 1, 90) ** 2), color=col, alpha=.45, lw=0)
        ax.add_patch(Ellipse((x, 0), w, .3 * w, fill=False, ec=col, lw=1.4))
        ax.plot([x - w / 2] * 2, [0, h], color=col, lw=1.4)
        ax.plot([x + w / 2] * 2, [0, h], color=col, lw=1.4)
    ax.add_patch(Ellipse((x, h), w, .3 * w, fill=False, ec=col, lw=1.6, ls=ls))


def sixth(pdf):
    f = page("На чём держится связь 1: низкие цилиндры", "Линейное усиление (Ясвал, теорема 3.1). Множества Мандельброта здесь уже нет, только динамика")
    ax = f.add_axes([.03, .30, .40, .53])
    ax.set_xlim(-1.18, 1.18)
    ax.set_ylim(-1.1, 1.1)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.add_patch(Circle((0, 0), 1, fc="#f4f6f9", ec=INK, lw=2))
    ax.add_patch(Circle((0, 0), .80, fill=False, ec=BAD, lw=16, alpha=.30))
    pts = [(.42 * np.cos(t), .42 * np.sin(t)) for t in np.pi / 2 + 2 * np.pi * np.arange(5) / 5]
    for k, (px, py) in enumerate(pts):
        ax.add_patch(Circle((px, py), .165, fc=SOFT[COPY], ec=COPY, lw=1.6, ls=(0, (3, 2))))
        ax.add_patch(Circle((px, py), .085, fc=COPY, ec="none"))
        ax.text(px, py, f"K{'₀₁₂₃₄'[k]}", color="white", fontsize=9, ha="center", va="center", weight="bold")
    ax.text(.80, .86, "U", fontsize=17, weight="bold")
    ax.text(0, 0, "p = 5", fontsize=13, ha="center", va="center")
    ax.text(0, -.80, "кольцо A", color=BAD, fontsize=12.5, weight="bold", ha="center", va="center")
    bx = f.add_axes([.45, .29, .53, .53])
    for k in range(5):
        cylinder(bx, 1.12 * k, .55, COPY)
    cylinder(bx, 6.6, .16, BAD)
    cylinder(bx, 6.6, 1.15, MUT, ls=(0, (4, 3)))
    bx.set_xlim(-.7, 7.6)
    bx.set_ylim(-2.2, 3.2)
    bx.set_aspect("equal")
    bx.axis("off")
    bx.text(2.24, 1.15, "p цилиндров высоты h", ha="center", color=COPY, fontsize=13, weight="bold")
    bx.text(6.6, -.62, "высота μ", ha="center", color=BAD, fontsize=13, weight="bold")
    bx.text(6.6, 1.5, "место, которое\nесть всегда", ha="center", color=MUT, fontsize=11)
    bx.text(2.24, -.62, "по одному вокруг каждого Kⱼ", ha="center", color=MUT, fontsize=11)
    f.text(.05, .245, "c₀ · p / h  −  p   ≤   1 / μ", fontsize=22, weight="bold", va="center")
    f.text(.05, .125, "Кольцо разворачивается в цилиндр с окружностью 1.\nСиние окружают множества Жюлиа K₀, …, Kₚ₋₁ цикла,\nих высота h. Красный окружает весь цикл, его высота μ.\nПостоянная c₀ > 0 одна на все отображения.", va="center", linespacing=1.45)
    f.text(.55, .245, "Как это работает", fontsize=14, weight="bold")
    f.text(.55, .125, "Если синие цилиндры очень низкие, то красный\nпримерно в p раз ниже. Но вокруг цикла есть место,\n5 < |z| < 8, и низким он быть не может. Значит, h\nне меньше некоторого числа. Отсюда и берётся C.", va="center", linespacing=1.45)
    pdf.savefig(f)
    plt.close(f)


MATH = ["DejaVu Sans", "DejaVu Math TeX Gyre"]


def node(ax, x, y, s, col=INK, size=20):
    ax.text(x, y, s, fontsize=size, weight="bold", color=col, ha="center", va="center", family=MATH)


def edge(ax, p, q, s="", col=INK, off=(0, 2.2), gap=4.2, dash=False, size=14):
    p, q = np.array(p, float), np.array(q, float)
    d = (q - p) / np.hypot(*(q - p))
    arrow(ax, p + gap * d, q - gap * d, col, lw=1.9, **({"ls": (0, (4, 2))} if dash else {}))
    m = (p + q) / 2 + off
    ax.text(*m, s, fontsize=size, ha="center", va="center", color=col, family=MATH)


def canvas(f):
    ax = f.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 141.4)
    ax.set_ylim(0, 100)
    ax.axis("off")
    return ax


def seventh(pdf):
    f = page("Коммутативные диаграммы", "Любые два пути по стрелкам с общими концами дают одно и то же отображение")
    ax = canvas(f)
    ax.text(7, 79.5, "1. Плоскость параметра", fontsize=14, weight="bold")
    X, Y = (13, 40, 67), (68, 46)
    ax.add_patch(FancyBboxPatch((8, 40), 36, 34, boxstyle="round,pad=0,rounding_size=1.5", fc=SOFT[OK], ec="none"))
    ax.add_patch(FancyBboxPatch((45.5, 40), 27, 34, boxstyle="round,pad=0,rounding_size=1.5", fc=SOFT[BAD], ec="none"))
    for (x, y, t, c) in ((X[0], Y[0], "𝔻", INK), (X[1], Y[0], "H₀", OK), (X[2], Y[0], "M", COPY), (X[0], Y[1], "𝔻", INK), (X[1], Y[1], "H", OK), (X[2], Y[1], "K", COPY)):
        node(ax, x, y, t, c)
    for y, t in ((Y[0], "ψ₀"), (Y[1], "ψ")):
        edge(ax, (X[0], y), (X[1], y), t)
        edge(ax, (X[1], y), (X[2], y), "⊂")
    edge(ax, (X[0], Y[0]), (X[0], Y[1]), "=", off=(-2.2, 0))
    edge(ax, (X[1], Y[0]), (X[1], Y[1]), "τ", off=(-2.4, 0))
    edge(ax, (X[2], Y[0]), (X[2], Y[1]), "τ", off=(2.4, 0))
    ax.text(26, 36.5, "конформный квадрат", color=OK, fontsize=12, ha="center", weight="bold")
    ax.text(59, 36.5, "только топологический", color=BAD, fontsize=12, ha="center", weight="bold")
    ax.text(80, 79.5, "2. Динамика при параметре c из K", fontsize=14, weight="bold")
    X2 = (90, 122)
    for (x, y, t) in ((X2[0], Y[0], "U′"), (X2[1], Y[0], "U"), (X2[0], Y[1], "ℂ"), (X2[1], Y[1], "ℂ")):
        node(ax, x, y, t)
    edge(ax, (X2[0], Y[0]), (X2[1], Y[0]), "p-я итерация z² + c", size=12.5)
    edge(ax, (X2[0], Y[1]), (X2[1], Y[1]), "z² + y", size=12.5)
    edge(ax, (X2[0], Y[0]), (X2[0], Y[1]), "h", off=(-2.4, 0))
    edge(ax, (X2[1], Y[0]), (X2[1], Y[1]), "h", off=(2.4, 0))
    ax.text(106, 36.5, "c = τ(y), h квазиконформно\n(у сателлитной копии: кроме корня)", color=MUT, fontsize=11, ha="center", va="center", linespacing=1.4)
    ax.text(7, 27.5, "Что здесь написано", fontsize=14, weight="bold")
    ax.text(7, 17, "τ: перенос всего M на копию K (настройка).\nH₀: главная кардиоида M, ψ₀(λ) = λ/2 − λ²/4.\nЛевый квадрат: ψ = τ ∘ ψ₀. Кардиоида переходит\nв H конформно, множитель цикла λ сохраняется.", va="center", fontsize=12, linespacing=1.5)
    ax.text(80, 27.5, "Где в диаграмме дыра", fontsize=14, weight="bold", color=BAD)
    ax.text(80, 17, "В правом квадрате τ непрерывно и взаимно\nоднозначно, но размер H на размер K само\nне переносит. Оценка Ясвала восполняет\nровно это.", va="center", fontsize=12, linespacing=1.5)
    pdf.savefig(f)
    plt.close(f)


def eighth(pdf):
    f = page("В какой категории мы окажемся", "Компактные хаусдорфовы пространства и непрерывные отображения")
    ax = canvas(f)
    ax.text(7, 79.5, "Гнездо: обратная последовательность, и NS говорит о её пределе", fontsize=14, weight="bold")
    X = (16, 38, 60, 82, 101, 124)
    for x, t in zip(X, ("M", "K₁", "K₂", "K₃", "…", "K∞")):
        node(ax, x, 68, t, BAD if t == "K∞" else COPY)
    for i in range(5):
        edge(ax, (X[i + 1], 68), (X[i], 68), "⊃" if i < 4 else "lim", size=13)
    ax.text(124, 60.5, "NS:  K∞ ≅ точка", color=BAD, fontsize=13, weight="bold", ha="center")
    ax.text(7, 60.5, "Точка: терминальный объект, в неё из любого X ведёт ровно одно отображение.", fontsize=12, color=MUT)
    ax.text(7, 51.5, "Лемма Йонеды: вместо K∞ смотрим на все отображения X → K∞", fontsize=14, weight="bold")
    boxes = ((7, "Размеры в плоскости c", "диаметр Kₙ → 0", COPY), (53, "Предел", "K∞ состоит из одной точки", MUT), (99, "Жёсткость в динамике", "два отображения z² + c с одним\nбесконечным адресом совпадают", OK))
    for x, a, b, c in boxes:
        ax.add_patch(FancyBboxPatch((x, 32), 36, 14, boxstyle="round,pad=0,rounding_size=1.2", fc=SOFT[c], ec=c, lw=1.8))
        ax.text(x + 1.8, 42.6, a, fontsize=12.5, weight="bold", va="center", color=INK if c == MUT else c)
        ax.text(x + 1.8, 36.7, b, fontsize=11, va="center", linespacing=1.4)
    for x in (43.6, 89.6):
        arrow(ax, (x, 39), (x + 8.8, 39), INK, "<|-|>")
    ax.text(48, 47.4, "компактность", fontsize=10.5, ha="center", color=MUT)
    ax.text(94, 47.4, "X = pt", fontsize=10.5, ha="center", color=MUT)
    ax.text(7, 24.5, "Что это даёт", fontsize=14, weight="bold", color=OK)
    ax.text(7, 14.5, "Можно забыть о размерах и доказывать, что адрес\nопределяет отображение. Обе равносильности у нас\nуже доказаны в Lean. Так закрыты сателлитные гнёзда\nс ограниченными периодами (жёсткость: Курик).", va="center", fontsize=12, linespacing=1.5)
    ax.text(75, 24.5, "Чего это не даёт", fontsize=14, weight="bold", color=BAD)
    ax.text(75, 14.5, "Вложение Йонеды вполне строгое: в новой категории\nинформации ровно столько же. Задача записана удобнее,\nно легче сама собой не стала. На ядре жёсткость\nпо-прежнему надо доказать.", va="center", fontsize=12, linespacing=1.5)
    pdf.savefig(f)
    plt.close(f)


def ninth(pdf):
    f = page("Аналогия с грассманианом: классифицирующее пространство", "Слева теорема 1.16 из книги Хэтчера (Vector Bundles and K-Theory, с. 29). Справа та же схема у нас")
    ax = canvas(f)
    for x0, head, tl, tr, bl, br, up, col in ((7, "Векторные расслоения", "f*(E)", "E", "X", "Gr", "f", COPY), (75, "Наш случай", "семейство над X", "z² + c", "X", "M", "χ", OK)):
        ax.add_patch(FancyBboxPatch((x0, 47), 59, 35, boxstyle="round,pad=0,rounding_size=1.5", fc=SOFT[col], ec="none"))
        ax.text(x0 + 2, 78.3, head, fontsize=14, weight="bold", color=col, va="center")
        xl, xr = x0 + 15, x0 + 46
        for x, y, t in ((xl, 70.5, tl), (xr, 70.5, tr), (xl, 53, bl), (xr, 53, br)):
            node(ax, x, y, t, size=14 if len(t) > 8 else 18)
        edge(ax, (xl, 70.5), (xr, 70.5), "", gap=5) if col == COPY else arrow(ax, (xl + 12.3, 70.5), (xr - 7, 70.5), INK, lw=1.9)
        edge(ax, (xl, 53), (xr, 53), up)
        edge(ax, (xl, 70.5), (xl, 53))
        edge(ax, (xr, 70.5), (xr, 53))
    rows = (("Что классифицируем", "векторные расслоения над X", "семейства квадратично-подобных\nотображений, множества Жюлиа связны"),
            ("Универсальный объект", "универсальное расслоение E → Gr", "семейство z² + c над M"),
            ("Классы над X", "отображения X → Gr\nс точностью до гомотопии", "сами отображения X → M, без гомотопий\n(Дуади и Хаббард: выпрямление)"),
            ("Что ещё хочется", "слои линейны, Gr состоит\nиз линейных подпространств", "M не линейно. Линейный объект появляется\nв касательных: следующая страница"))
    y = 41.5
    ax.text(48, y, "Расслоения", fontsize=12.5, weight="bold", color=COPY)
    ax.text(88, y, "Наш случай", fontsize=12.5, weight="bold", color=OK)
    for a, b, c in rows:
        ax.plot([7, 134], [y - 2, y - 2], color=REST, lw=1)
        y -= 8.3
        ax.text(7, y + 2.1, a, fontsize=12, weight="bold", va="center")
        ax.text(48, y + 2.1, b, fontsize=11.5, va="center", linespacing=1.35)
        ax.text(88, y + 2.1, c, fontsize=11.5, va="center", linespacing=1.35)
    pdf.savefig(f)
    plt.close(f)


def functional(a, p):
    """|l_a(1)| and |(f^(p-1))'(a)| at a center of period p, where l_a(v) = sum over k < p of v(f^k(0)) / (f^k)'(a)."""
    v, der, l = a, 1, 0
    for k in range(p):
        l += 1 / der
        if k < p - 1:
            der *= 2 * v
            v = v * v + a
    return abs(l), abs(der)


def tenth(pdf, rows):
    worst = 0
    for w in rows:
        a = complex(w["x"], w["y"])
        for _ in range(30):
            z, d = iterate(a, w["p"])
            a -= z / d
        l, der = functional(a, w["p"])
        worst = max(worst, abs(1 / (2 * der ** 2 * l) / w["r"] - 1))
    print("formula for r, worst relative error", worst)
    assert worst < 1e-8
    f = page("Линейный объект: гиперплоскость и точка грассманиана", "Тот же приём, что у сферы (Хэтчер, с. 29): точка поверхности переходит в свою касательную плоскость")
    ax = f.add_axes([.03, .36, .43, .47])
    ax.set_xlim(-3.2, 3.5)
    ax.set_ylim(-2.1, 2.3)
    ax.axis("off")
    ax.add_patch(FancyBboxPatch((-3.1, -2), 6.4, 4.1, boxstyle="round,pad=0,rounding_size=.15", fc="#f4f6f9", ec=REST))
    y = np.linspace(-1.75, 1.75, 80)
    for x0, k in ((-2.2, .10), (-.9, -.07), (.4, .09), (1.7, -.10)):
        x = lambda t: x0 + .12 * t + k * t * t + .03 * t ** 3
        ax.plot(x(y), y, color=COPY, lw=2.2)
        t = np.array([-.85, .85])
        ax.plot(x0 + .12 * t, t, color=BAD, lw=2.6)
        ax.plot(x0, 0, "o", color=INK, ms=7, zorder=5)
    arrow(ax, (-3.0, 0), (3.1, 0), OK, lw=2.4)
    ax.text(2.55, .16, "z² + c", color=OK, fontsize=13, weight="bold", ha="center")
    ax.text(-2.95, 1.78, "𝓑", fontsize=18, weight="bold", family=MATH)
    ax.text(-1.45, 1.5, "одна\nдинамика", color=COPY, fontsize=10, ha="center", va="center", bbox=dict(fc="#f4f6f9", ec="none", pad=1.5), zorder=6)
    ax.text(.55, -.62, "ker ℓ", color=BAD, fontsize=13, weight="bold")
    over = canvas(f)
    X, Y = (83, 122), (76, 51)
    for x, yy, t in ((X[0], Y[0], "ker ℓ"), (X[1], Y[0], "E"), (X[0], Y[1], "центры копий"), (X[1], Y[1], "Gr = P(𝓑*)")):
        node(over, x, yy, t, BAD if t == "ker ℓ" else INK, 14 if len(t) > 6 else 18)
    arrow(over, (90, Y[0]), (118, Y[0]), INK, lw=1.9)
    arrow(over, (95.5, Y[1]), (111, Y[1]), INK, lw=1.9)
    over.text(103.3, 53.3, "a ↦ [ℓ]", fontsize=12.5, ha="center", family=MATH)
    edge(over, (X[0], Y[0]), (X[0], Y[1]))
    edge(over, (X[1], Y[0]), (X[1], Y[1]))
    over.text(102.5, 43.5, "Gr: все гиперплоскости в 𝓑", fontsize=11.5, color=MUT, ha="center", family=MATH)
    over.text(5.5, 33, "Объекты", fontsize=14, weight="bold")
    over.text(5.5, 18.5, "𝓑: пространство отображений вида z² + …, локально\nлинейное. Отображения с одной динамикой образуют\nв нём поверхность коразмерности 1 (Любич). Касательная\nк ней: ядро функционала\nℓ(v) = Σ v(fᵏ(0)) / (fᵏ)′(a),   k = 0, …, p − 1.", va="center", fontsize=11.5, linespacing=1.55, family=MATH)
    over.text(75, 33, "Размер читается с точки грассманиана", fontsize=14, weight="bold", color=OK)
    over.text(75, 26.3, "1 / r  =  2 · |(fᵖ⁻¹)′(a)|² · |ℓ(1)|", fontsize=15, weight="bold", va="center")
    over.text(75, 20.3, f"Проверено на {len(rows)} копиях, ошибка меньше 10⁻⁸.", fontsize=11, color=MUT, va="center")
    over.text(75, 10.5, "Не хватает: формула видит только центр. Нужно, чтобы\nкрасная плоскость не прижималась к зелёной прямой\nни в одной точке копии, с одним запасом на все этажи.", fontsize=11.5, va="center", linespacing=1.5, color=BAD)
    pdf.savefig(f)
    plt.close(f)


def eleventh(pdf):
    f = page("Может ли недостающее быть простым", "Рабочая гипотеза владельца проекта: последние связи тривиальны, но их трудно найти среди общих теорий")
    ax = canvas(f)
    ax.text(7, 80, "За", fontsize=14, weight="bold", color=OK)
    ax.text(7, 71.5, "Оба утверждения короткие. У всех измеренных копий\nотношение размеров почти одно и то же. Связь 1 сводится\nк одному неравенству о цилиндрах.", va="center", fontsize=11.5, linespacing=1.5)
    ax.text(75, 80, "Против", fontsize=14, weight="bold", color=BAD)
    ax.text(75, 71.5, "Вместе связи дают MLC на ядре. На бумаге до Ясвала\nполучались только частные случаи. В обзоре Дудко (2025)\nнеограниченный сателлитный случай: открытая задача 4.3.", va="center", fontsize=11.5, linespacing=1.5)
    ax.text(7, 60, "Что уже проверено", fontsize=14, weight="bold")
    rows = (("Только компактность", "не хватает", "есть модель с теми же свойствами, где NS неверна (exists_model)", BAD),
            ("Топологические инварианты предела", "не хватает", "предел всегда связный и без дыр, когомологии как у точки", BAD),
            ("Быстрый рост периодов", "работает", "все гнёзда вне ядра (finite_large, shrinks_of_level_bound)", OK),
            ("Неравенство полосы и лучи", "частично", "даёт условие на глубокие уровни; его область не доказана", MUT),
            ("Линейное усиление", "открыто", "сейчас нужно с одной постоянной для всех отображений", COPY),
            ("Угол гиперплоскости и прямой z² + c", "открыто", "нужна оценка, общая для всей копии и всех этажей", COPY))
    y = 55.5
    for a, b, c, col in rows:
        ax.plot([7, 134], [y, y], color=REST, lw=1)
        ax.text(7, y - 3.1, a, fontsize=11.5, weight="bold", va="center")
        ax.text(53, y - 3.1, b, fontsize=11.5, weight="bold", color=INK if col == MUT else col, va="center")
        ax.text(70, y - 3.1, c, fontsize=11, va="center")
        y -= 6.2
    ax.plot([7, 134], [y, y], color=REST, lw=1)
    ax.text(7, 10.5, "Итог: не доказано ни то, что короткий путь есть, ни то, что его нет.\nКаждый отсеянный вариант сужает поиск, поэтому список ведётся в docs/plans/links.md.", fontsize=12.5, va="center", linespacing=1.5, weight="bold")
    pdf.savefig(f)
    plt.close(f)


def twelfth(pdf):
    f = page("План: независимое доказательство", "Цель: без кода Курика и без результатов Ясвала, на общих фактах из Mathlib и Tau Ceti")
    ax = canvas(f)
    ax.text(7, 79.5, "Covering Lemma (Кан, Любич)", fontsize=14, weight="bold")
    items = (("1. Неравенство Харди в полуплоскости", "∫ v²/y² ≤ 4 ∫ |∇v|²   готово в Lean", OK),
             ("2. Много дисков или мало", "короткий уровень даёт широкое кольцо   готово в Lean", OK),
             ("3. Явная формула для f степени D", "прирост площади не больше C · D²   готово в Lean", OK),
             ("4. Произведение вместо принципа максимума", "b · v вместо v ≥ b   готово в Lean", OK),
             ("5. Сборка", "для полуплоскости готово в Lean; общие области ещё нет", OK))
    y = 67
    for k, (t, u, c) in enumerate(items):
        ax.add_patch(FancyBboxPatch((7, y), 62, 9, boxstyle="round,pad=0,rounding_size=1.1", fc=SOFT[c], ec=c, lw=1.7))
        ax.text(8.8, y + 6.1, t, fontsize=12, weight="bold", va="center")
        ax.text(8.8, y + 2.6, u, fontsize=10.8, va="center")
        if k < 4:
            arrow(ax, (38, y - .2), (38, y - 2.3), MUT, lw=1.4)
        y -= 11.5
    x = 77
    ax.text(x, 79.5, "Дальше", fontsize=14, weight="bold")
    items = (("Частный случай с бумаги", "например, ограниченные примитивные периоды (Кан)", BAD),
             ("Гнездо кусков для DetachedLink", "куски параметрического пазла выбираем сами", BAD),
             ("Сателлиты с неограниченными q", "открытая задача 4.3 в обзоре Дудко", BAD))
    y = 67
    for k, (t, u, c) in enumerate(items):
        ax.add_patch(FancyBboxPatch((x, y), 57, 9, boxstyle="round,pad=0,rounding_size=1.1", fc=SOFT[c], ec=c, lw=1.7))
        ax.text(x + 1.8, y + 6.1, t, fontsize=12, weight="bold", va="center")
        ax.text(x + 1.8, y + 2.6, u, fontsize=10.8, va="center")
        y -= 11.5
    ax.text(x, 37, "Откуда шаги", fontsize=13, weight="bold", va="center")
    ax.text(x, 26.5, "К. Драч, arXiv:2611.17326 (ноябрь 2026).\nШаги 1–4 упрощены у нас: без гармонических\nфункций, линий уровня и выпуклости.\nВ Lean: всё для рациональных отображений\nполуплоскости.", fontsize=11.3, va="center", linespacing=1.5)
    ax.text(7, 12.5, "Зелёное: в Lean.  Серое: есть на бумаге.  Красное: открыто или только в статьях.", fontsize=12, va="center", weight="bold")
    ax.text(7, 7.2, "Covering Lemma сама по себе связи не закрывает. Полный успех равен новому доказательству MLC, гарантии нет.", fontsize=11.3, va="center")
    pdf.savefig(f)
    plt.close(f)


if __name__ == "__main__":
    np.seterr(all="ignore")
    rows = json.load(open(sys.argv[1]))["rows"]
    with PdfPages(sys.argv[2], metadata={"Title": "Две связи NS с оценками Ясвала", "CreationDate": None}) as pdf:
        zeroth(pdf)
        first(pdf)
        second(pdf, rows)
        third(pdf)
        for g in (fourth, fifth, sixth, seventh, eighth, ninth):
            g(pdf)
        tenth(pdf, rows)
        eleventh(pdf)
        twelfth(pdf)
