#!/usr/bin/env python3
"""docs/archive/necklace_gap.pdf: what is missing in the proof of the necklace statement without Jaswal's estimates (seven pages, in Russian).

    python3 scripts/ns_gap_figure.py docs/necklace/gap_ratios.json docs/archive/necklace_gap.pdf

The first file, from scripts/ns_gap_measure.py, holds the measured ratios of the diameter of a primitive copy to the conformal radius of its main component."""
import json
import sys

import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.patches import Circle, Ellipse, FancyArrowPatch, FancyBboxPatch, Rectangle

INK, MUT, OK, BAD, COPY, REST, BG = "#1d2433", "#6b7280", "#1f8a5b", "#d1495b", "#3b5b92", "#c9ced8", "#ffffff"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 12, "text.color": INK, "axes.edgecolor": MUT, "xtick.color": MUT, "ytick.color": MUT, "pdf.fonttype": 42})


def page(title, sub):
    f = plt.figure(figsize=(11.69, 8.27), facecolor=BG)
    f.text(.05, .93, title, fontsize=20, weight="bold", va="center")
    f.text(.05, .875, sub, fontsize=12.5, color=MUT, va="center")
    return f


def copy_picture(ax, a, p, r, half, n=900):
    x = np.linspace(-half, half, n) * r
    c = a + x[None, :] + 1j * x[:, None]
    z = np.zeros_like(c)
    w, lam = 0, 1
    for _ in range(p - 1):
        w = w * w + a
        lam *= 2 * w
    b = 3.2 / abs(lam)
    esc = np.zeros(c.shape)
    small = np.ones(c.shape, bool)
    seen = np.zeros(c.shape, int)
    alive = np.ones(c.shape, bool)
    dz = np.zeros_like(c)
    with np.errstate(all="ignore"):
        for k in range(1, 901):
            dz = np.where(alive, 2 * z * dz + 1, dz)
            z = np.where(alive, z * z + c, z)
            out = alive & (abs(z) > 50)
            esc[out] = k
            alive &= ~out
            if k % p == 0:
                small &= abs(z) < b
                seen += small
        dist = np.where(esc > 0, abs(z) * np.log(abs(z)) / abs(dz), 0)
    # the component: the multiplier of the attracting cycle
    y, m = z.copy(), np.ones_like(c)
    start = z.copy()
    with np.errstate(all="ignore"):
        for _ in range(p):
            m = m * 2 * y
            y = y * y + c
    comp = alive & small & (abs(m) < 1) & (abs(y - start) < 1e-5 * b)
    px = 2 * half * r / n
    line = dist < px * .9
    img = np.ones(c.shape + (3,))
    rgb = matplotlib.colors.to_rgb
    img[line] = rgb(REST)
    # near points of the copy: many small returns before the escape
    img[(dist < px * 1.3) & (esc > 0) & (seen >= 4)] = rgb(COPY)
    img[alive & ~small] = rgb(REST)
    img[(alive & small)] = rgb(COPY)
    img[comp] = rgb(OK)
    ax.imshow(img, extent=[-half, half, -half, half], origin="lower", interpolation="lanczos")
    ax.set_xticks([])
    ax.set_yticks([])
    for s in ax.spines.values():
        s.set_visible(False)


def arrow(ax, p, q, col=INK, style="-|>", lw=1.8, **k):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle=style, mutation_scale=14, color=col, lw=lw, shrinkA=0, shrinkB=0, **k))


def first(pdf):
    f = page("Чего не хватает: копия не намного больше своей компоненты", "Настоящая копия множества Мандельброта, период 3, центр c = −1,7549")
    ax = f.add_axes([.04, .07, .56, .76])
    a, p = -1.7548776662466927, 3
    z, d, lam = 0, 0, 1
    for k in range(p):
        d = 2 * z * d + 1
        z = z * z + a
        lam *= 2 * z if k < p - 1 else 1
    r = 1 / abs(2 * lam * d)
    copy_picture(ax, a, p, r, 6.2)
    ax.add_patch(Circle((0, 0), 5, fill=False, ec=BAD, lw=2.4, ls=(0, (5, 3))))
    arrow(ax, (-3.72, -2.75), (1.0, -2.75), INK, "<|-|>")
    ax.text(-1.4, -3.15, "диаметр копии", ha="center", va="top", fontsize=13)
    arrow(ax, (0, 0), (5 * np.cos(.9), 5 * np.sin(.9)), BAD)
    ax.text(3.55, 3.0, "C · r", color=BAD, fontsize=15, weight="bold")
    x = .64
    f.text(x, .77, "Зелёное: главная компонента", color=OK, fontsize=14, weight="bold")
    f.text(x, .665, "Её размер r мы контролируем.\nКомпоненты разных копий не\nпересекаются, поэтому их площади\nстремятся к нулю.", va="center", linespacing=1.45)
    f.text(x, .54, "Синее: вся копия", color=COPY, fontsize=14, weight="bold")
    f.text(x, .455, "Компонента вместе со всеми\nсателлитами и нитями. Именно её\nдиаметр должен стремиться к нулю.", va="center", linespacing=1.45)
    f.text(x, .34, "Красное: недостающая теорема", color=BAD, fontsize=14, weight="bold")
    f.text(x, .185, "Копия лежит в круге радиуса C · r,\nи C одна и та же для всех копий.\n\nНа картинке это видно. Доказать это\nдля всех копий сразу мы не умеем.\nЯсвал доказал это для примитивных,\nа для сателлитов похожую оценку.", va="center", linespacing=1.45)
    pdf.savefig(f)
    plt.close(f)


def blob(ax, x, y, long, rad, col, wiggle=0.0):
    t = np.linspace(-1, 1, 200)
    ax.plot(x + t * long, y + wiggle * np.sin(7 * t) * (1 - t * t), color=col, lw=2.2, solid_capstyle="round")
    for s in np.linspace(-.92, .92, 13):
        yy = y + wiggle * np.sin(7 * s) * (1 - s * s)
        ax.plot([x + s * long] * 2, [yy - .05 * (1 - s * s), yy + .05 * (1 - s * s)], color=col, lw=1.4)
    ax.add_patch(Ellipse((x, y), 2 * rad, 2 * rad * 2.64, color=OK, zorder=3))


def second(pdf):
    f = page("Почему без этой теоремы доказательство не замыкается", "Цепочка вложенных копий K₁ ⊃ K₂ ⊃ K₃ ⊃ … Зелёные компоненты уменьшаются в обоих случаях")
    for j, (l, title, col) in enumerate(((.05, "Так должно быть", OK), (.535, "Этого мы не можем исключить", BAD))):
        ax = f.add_axes([l, .27, .42, .50])
        ax.set_xlim(-1.2, 1.2)
        ax.set_ylim(-4.6, .75)
        ax.axis("off")
        f.text(l, .80, title, fontsize=16, weight="bold", color=col)
        for n in range(5):
            rad = .15 * .55 ** n
            y = -n * 1.0
            if j == 0:
                ax.add_patch(Ellipse((0, y), 2 * 5 * rad, 5.4 * rad, color=COPY, alpha=.28, lw=0))
                blob(ax, 0, y, 5 * rad, rad, COPY)
            else:
                blob(ax, 0, y, .88 - .02 * n, rad, COPY, .10)
            ax.text(-1.18, y, f"K{'₁₂₃₄₅'[n]}", fontsize=13, va="center")
        if j:
            for s in (-.80, .80):
                ax.plot([s, s], [.35, -4.35], color=BAD, lw=1.4, ls=(0, (4, 3)))
    f.text(.05, .165, "Копия не больше C · r. Компоненты стремятся\nк нулю, значит, и копии стягиваются в точку.\nЭто и есть NS.", va="center", linespacing=1.5, fontsize=13)
    f.text(.535, .165, "Компоненты стремятся к нулю, а копии остаются\nдлинными и тонкими. В пределе не точка, а целый\nконтинуум, и NS неверна. На деле такого нет,\nно это «нет» и надо доказать.", va="center", linespacing=1.5, fontsize=13)
    pdf.savefig(f)
    plt.close(f)


def box(ax, x, y, w, h, text, col, dash=False, fill=None, size=12):
    ax.add_patch(FancyBboxPatch((x - w / 2, y - h / 2), w, h, boxstyle="round,pad=0,rounding_size=.12", fc=fill or "white", ec=col, lw=2.2, ls=(0, (5, 3)) if dash else "-"))
    ax.text(x, y, text, ha="center", va="center", fontsize=size, linespacing=1.35)


def third(pdf):
    f = page("Где дыра в цепочке доказательства", "Зелёное доказано в Lean без оценок размера копий. Красное закрыто только оценками Ясвала")
    ax = f.add_axes([.04, .05, .92, .78])
    ax.set_xlim(0, 12)
    ax.set_ylim(0, 7.6)
    ax.axis("off")
    box(ax, 2.0, 6.7, 3.3, 1.1, "сателлиты,\nпериоды ограничены", OK, fill="#e8f5ee")
    box(ax, 6.0, 6.7, 3.3, 1.1, "сателлиты, периоды\nне ограничены (4.3)", BAD, True, "#fdecee")
    box(ax, 10.0, 6.7, 3.3, 1.1, "бесконечно много\nпримитивных копий", BAD, True, "#fdecee")
    box(ax, 8.0, 4.75, 5.6, 1.15, "НЕ ХВАТАЕТ:  диаметр K(n+1) ≤ C(n) · r(n),\nгде сумма 1/C(n)² бесконечна", BAD, True, "#fdecee", 13)
    box(ax, 2.0, 4.75, 3.3, 1.15, "жёсткость: у цепочки\nодна общая точка", OK, fill="#e8f5ee")
    box(ax, 8.0, 3.05, 5.6, .95, "сравнение площадей: цепочка стягивается", OK, fill="#e8f5ee")
    box(ax, 5.0, 1.6, 4.6, .95, "NS: все цепочки стягиваются", INK, fill="#eef1f6", size=14)
    box(ax, 5.0, .35, 4.6, .7, "M локально связно (MLC)", INK, fill="#eef1f6", size=14)
    for p, q, c in (((2, 6.15), (2, 5.33), OK), ((6, 6.15), (6.9, 5.33), BAD), ((10, 6.15), (9.1, 5.33), BAD), ((8, 4.17), (8, 3.53), BAD), ((2, 4.17), (3.6, 2.08), OK), ((8, 2.57), (6.4, 2.08), OK)):
        arrow(ax, p, q, c, lw=2.2)
    arrow(ax, (5, 1.12), (5, .7), OK, "<|-|>", 2.2)
    ax.text(5.2, .91, "равносильны", fontsize=11, color=OK, va="center")
    ax.text(10.95, 4.05, "сюда и вставлены\nоценки Ясвала", fontsize=12, color=BAD, ha="center", va="top", style="italic")
    pdf.savefig(f)
    plt.close(f)


def fourth(pdf, data):
    rows = data["rows"]
    f = page("Что придётся доказать самим", "Слева: численно оценка верна. Справа: шаг, которого нет")
    ax = f.add_axes([.075, .36, .37, .42])
    rng = np.random.default_rng(1)
    ps = sorted({x["p"] for x in rows})
    for p in ps:
        q = [x["q"] for x in rows if x["p"] == p]
        ax.scatter(p + rng.uniform(-.22, .22, len(q)), q, s=13, color=COPY, alpha=.6, lw=0)
    ax.axhline(data["M"], color=OK, lw=1.6, ls=(0, (5, 3)))
    ax.text(ps[0] - .3, data["M"] - .2, "само M", color=OK, ha="left", va="top", fontsize=11)
    ax.set_ylim(0, 7)
    ax.set_xticks(ps)
    ax.set_xlabel("период примитивной копии", color=INK)
    ax.set_title("диаметр копии / r", loc="left", fontsize=12.5, color=INK)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    lo, hi = min(x["q"] for x in rows), max(x["q"] for x in rows)
    t = lambda v: f"{v:.1f}".replace(".", ",")
    f.text(.05, .17, f"Измерено {len(rows)} примитивных копий периодов {ps[0]}–{ps[-1]},\nотношение от {t(lo)} до {t(hi)}. Счёт приближённый,\nпо крайним точкам копий. Числа подсказывают,\nчто теорема верна, но ничего не доказывают:\nкопий бесконечно много.", va="center", linespacing=1.45)
    ax = f.add_axes([.50, .30, .47, .50])
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 6.2)
    ax.set_aspect("equal")
    ax.axis("off")
    for x, R, col, name in ((2.3, 1.75, OK, "толстое кольцо"), (7.7, .92, BAD, "тонкое кольцо")):
        ax.add_patch(Circle((x, 3.6), R, fc=col, alpha=.16, lw=0))
        ax.add_patch(Circle((x, 3.6), R, fill=False, ec=col, lw=2))
        t_ = np.linspace(0, 2 * np.pi, 400)
        q = .68 * (1 + .10 * np.cos(5 * t_) + .05 * np.cos(11 * t_))
        ax.fill(x + q * np.cos(t_), 3.6 + q * np.sin(t_), color=COPY)
        ax.text(x, 5.75, name, ha="center", color=col, fontsize=14, weight="bold")
    ax.text(2.3, 1.35, "малое множество Жюлиа\nхорошо отделено: копия\nсоизмерима с компонентой", ha="center", va="top", linespacing=1.35, fontsize=11.5)
    ax.text(7.7, 1.35, "отделено плохо:\nо размере копии\nничего не известно", ha="center", va="top", linespacing=1.35, fontsize=11.5)
    f.text(.52, .17, "Нужен шаг: «если кольцо тонкое на этом уровне,\nто на предыдущем оно было ещё тоньше». Назад без\nконца идти нельзя, и кольца не могут утоньшаться.\n\nДля всех примитивных копий и для сателлитов\nс большими периодами доказательства без Ясвала\nмы не нашли.", va="center", linespacing=1.45)
    pdf.savefig(f)
    plt.close(f)


def returns(c, p, b, n=120):
    """True where the critical orbit comes back to |z| < b after every p steps."""
    z = np.zeros_like(c)
    ok = np.ones(c.shape, bool)
    with np.errstate(all="ignore"):
        for k in range(n):
            for _ in range(p):
                z = z * z + c
            ok &= abs(z) < b
            z = np.where(ok, z, 0)
    return ok


def fifth(pdf):
    f = page("K-теория размера не видит", "Слева настоящее M. Справа оно же после непрерывной деформации плоскости")
    n = 1000
    ext = 3.3
    x = np.linspace(-ext, ext, n)
    w = x[None, :] - .35 + 1j * x[:, None]
    for j, pw in enumerate((1.0, 2.05)):
        ax = f.add_axes([.04 + .47 * j, .27, .45, .55])
        rho = np.maximum(abs(w), 1e-9)
        r0 = .76
        c = np.where(rho > r0, w / rho * r0 * (rho / r0) ** (1 / pw), w)   # the inverse of the deformation
        z = np.zeros_like(c)
        dz = np.zeros_like(c)
        alive = np.ones(c.shape, bool)
        dist = np.zeros(c.shape)
        with np.errstate(all="ignore"):
            for _ in range(500):
                dz = np.where(alive, 2 * z * dz + 1, dz)
                z = np.where(alive, z * z + c, z)
                out = alive & (abs(z) > 100)
                dist[out] = (abs(z) * np.log(abs(z)) / abs(dz))[out]
                alive &= ~out
        img = np.ones(c.shape + (3,))
        img[alive | (dist < 2 * ext / n * (1.1 if j == 0 else .75))] = matplotlib.colors.to_rgb(COPY)
        img[abs(1 - np.sqrt(1 - 4 * c)) < 1] = matplotlib.colors.to_rgb(OK)
        ax.imshow(img, extent=[-ext, ext, -ext, ext], origin="lower", interpolation="lanczos")
        ax.set_ylim(-2.7, 2.7)
        ax.axis("off")
    f.text(.27, .235, "диаметр ≈ 5 r", ha="center", fontsize=15, weight="bold", color=OK)
    f.text(.74, .235, "компонента та же, диаметр больше", ha="center", fontsize=15, weight="bold", color=BAD)
    f.text(.05, .115, "Для топологии это один и тот же объект. K-теория\nобоих такая же, как у точки: K⁰ = ℤ, K¹ = 0. Поэтому\nиз одной топологии оценка размера не следует:\nдеформацией отношение можно сделать любым.", va="center", linespacing=1.5, fontsize=12.5)
    f.text(.53, .115, "Что топология всё же даёт: обходя копию один раз,\nзначение fᵖ(0) обходит ноль ровно один раз.\nПоэтому копия целая и центр у неё один.\nРазмер приходит из другого места, см. дальше.", va="center", linespacing=1.5, fontsize=12.5)
    pdf.savefig(f)
    plt.close(f)


def unfold(a, p):
    """The parameter plane around a copy in the coordinates (angle, height) of the value f^p(0); height 0 is the tip of the model copy."""
    z, d, lam, near = 0, 0, 1, 9
    for k in range(p):
        d = 2 * z * d + 1
        z = z * z + a
        if k < p - 1:
            lam *= 2 * z
            near = min(near, abs(z))
    top = np.log(near * abs(lam) / 2)
    th = np.linspace(0, 2 * np.pi, 721)
    hs = np.linspace(-2.6, top, 300)
    c = np.full(th.shape, a, complex)
    out = []
    for h in hs:
        val = 2 / abs(lam) * np.exp(h + 1j * th) * (abs(lam * d) / (lam * d)) * d / abs(d)
        if h == hs[0]:
            c = a + val / d
        for _ in range(12):
            z = np.zeros_like(c)
            dd = np.zeros_like(c)
            for _j in range(p):
                dd = 2 * z * dd + 1
                z = z * z + c
            c = c - (z - val) / dd
        out.append(c.copy())
    c = np.array(out)
    return th, hs, c, returns(c, p, 3.2 / abs(lam)), top


def sixth(pdf):
    f = page("Лишняя размерность: развернём кольцо вокруг копии в цилиндр", "Настоящие данные. Координаты: угол и логарифм модуля значения fᵖ(0) в параметре c")
    for j, (a, p, name, col) in enumerate(((-1.940799806529485, 4, "высокий цилиндр: период 4, c ≈ −1,941", OK), (0.37860812413292505 + 0.09855801111837961j, 9, "низкий цилиндр: период 9, у точки возврата M", BAD))):
        th, hs, c, mask, top = unfold(a, p)
        ax = f.add_axes([.015 + .48 * j, .25, .27, .60], projection="3d")
        st = 5
        T, H = np.meshgrid(th[::st], hs[::st])
        m = mask[::st, ::st]
        rgb = np.empty(m.shape + (4,))
        rgb[...] = matplotlib.colors.to_rgba(col, .20)
        rgb[(H < 0)] = matplotlib.colors.to_rgba(REST, .55)
        rgb[m] = matplotlib.colors.to_rgba(COPY, 1)
        ax.plot_surface(np.cos(T), np.sin(T), H, facecolors=rgb, rstride=1, cstride=1, lw=0, antialiased=False, shade=False)
        ax.set_zlim(-2.6, 5)
        ax.set_box_aspect((1, 1, 2.0), zoom=1.45)
        ax.view_init(16, 150)
        ax.axis("off")
        bx = f.add_axes([.30 + .475 * j, .37, .165, .385])
        bx.imshow(np.where(mask[..., None], matplotlib.colors.to_rgb(COPY), np.where((np.repeat(hs[:, None], mask.shape[1], 1) < 0)[..., None], (.93, .94, .96), np.array(matplotlib.colors.to_rgb(col)) * .22 + .78)), extent=[0, 1, -2.6, top], origin="lower", aspect="auto")
        bx.set_ylim(-2.6, 5)
        bx.set_xticks([0, 1], ["0", "1 оборот"])
        bx.set_yticks([0, round(top, 1)], ["0", f"{top:.1f}".replace(".", ",")])
        for s in ("top", "right"):
            bx.spines[s].set_visible(False)
        bx.annotate("", (.5, top), (.5, 0), arrowprops=dict(arrowstyle="<|-|>", color=INK, lw=1.6))
        bx.text(.54, top / 2, "запас", fontsize=12, va="center")
        f.text(.05 + .48 * j, .81, name, fontsize=13, weight="bold", color=col)
    f.text(.05, .17, "Синее: копия, внизу цилиндра. Закрашенное над ней:\nпустое кольцо, его высота и есть лишняя размерность.\n\nЕсли кольцо высокое, у копии нет свободы: она почти\nлинейная картинка самого M.", va="center", linespacing=1.5, fontsize=12.5)
    f.text(.53, .17, "Если кольцо низкое, картинка может сильно исказиться,\nи связь диаметра с размером компоненты слабеет.\n\nТеорема, которой не хватает, теперь звучит так:\nкольцо не бывает слишком низким.", va="center", linespacing=1.5, fontsize=12.5)
    pdf.savefig(f)
    plt.close(f)


def seventh(pdf, data):
    f = page("Высота кольца управляет размером копии", "Те же 250 примитивных копий: чем выше кольцо, тем ближе отношение к его значению для M")
    ax = f.add_axes([.08, .30, .87, .50])
    h, q = [], []
    for x in data["rows"]:
        a, z, lam, near = complex(x["x"], x["y"]), 0, 1, 9
        for _ in range(1, x["p"]):
            z = z * z + a
            lam *= 2 * z
            near = min(near, abs(z))
        h.append(np.log(near * abs(lam) / 2))
        q.append(x["q"])
    h, q = np.array(h), np.array(q)
    ax.axvspan(0, 1.05, color=BAD, alpha=.10, lw=0)
    ax.text(.52, 6.55, "это надо\nзапретить", color=BAD, ha="center", va="top", fontsize=11.5, weight="bold")
    e = np.linspace(1.0, 10.5, 200)
    ax.fill_between(e, data["M"] - 3.4 * np.exp(-.95 * (e - .1)), data["M"] + 3.4 * np.exp(-.95 * (e - .1)), color=OK, alpha=.12, lw=0)
    ax.scatter(h, q, s=20, color=COPY, alpha=.65, lw=0)
    ax.axhline(data["M"], color=OK, lw=1.4, ls=(0, (5, 3)))
    ax.text(10.4, data["M"] + .06, "само M", color=OK, ha="right", va="bottom")
    ax.set_xlim(0, 10.5)
    ax.set_ylim(3.6, 6.7)
    ax.set_xlabel("высота кольца", color=INK)
    ax.set_title("диаметр копии / r", loc="left", fontsize=12.5, color=INK)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    f.text(.05, .125, "Перебор заменяется одной величиной. Доказать надо\nне «отношение ограничено», а «высота не меньше\nпостоянной», хотя бы на бесконечно многих уровнях\nкаждой цепочки.", va="center", linespacing=1.5, fontsize=12.5)
    f.text(.53, .125, "Высота грубая: по ближайшей другой точке цикла.\nЗелёная полоса проведена на глаз. Это наблюдение,\nа не доказательство. При большой высоте оно\nожидаемо; нижняя граница высоты и есть пробел.", va="center", linespacing=1.5, fontsize=12.5)
    pdf.savefig(f)
    plt.close(f)


def main():
    data = json.load(open(sys.argv[1]))
    with PdfPages(sys.argv[2], metadata={"Title": "Пробел в NS", "CreationDate": None}) as pdf:
        first(pdf)
        second(pdf)
        third(pdf)
        fourth(pdf, data)
        fifth(pdf)
        sixth(pdf)
        seventh(pdf, data)


if __name__ == "__main__":
    main()
