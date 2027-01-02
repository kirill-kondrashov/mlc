#!/usr/bin/env python3
"""docs/necklace/dependencies.pdf: on what the theorems of the necklace line still depend (three pages, in Russian).

    lake env lean --run scripts/proof_size.lean NAMES > sizes.txt
    python3 scripts/ns_dependencies_figure.py sizes.txt docs/necklace/dependencies.pdf

NAMES are the keys of ROWS below, with the prefix MLC. The paths of page 3 are from scripts/proof_path.lean."""
import sys

from matplotlib.backends.backend_pdf import PdfPages

from ns_gap_figure import BAD, COPY, INK, MUT, OK, REST, arrow, page, plt
from ns_links_figure import SOFT, FancyBboxPatch, canvas

ROWS = [("Necklace.necklace", "Сама NS, а с ней и MLC"),
        ("Necklace.primitiveLink", "Связь 1: примитивные копии"),
        ("Necklace.satelliteLink", "Связь 2: сателлиты"),
        ("Necklace.statement_of_coreLink", "CoreLink ⇒ NS"),
        ("Necklace.necklace_iff_locallyConnected", "NS ⇔ MLC"),
        ("Necklace.finite_large", "Больших копий конечное число"),
        ("Quadratic.rayNecklace_iff_locallyConnected", "NS (копии лучами) ⇔ MLC"),
        ("Necklace.small_of_gap", "Разрыв периодов ⇒ копия мала"),
        ("Necklace.locallyConnectedSpace_iff_rayCoreLink", "RayCoreLink ⇔ MLC"),
        ("Detached.locallyConnectedSpace_iff_detachedLink", "DetachedLink ⇔ MLC"),
        ("Covering.covering", "Covering Lemma, полуплоскость"),
        ("Quadratic.one_sided_inequality", "Одностороннее неравенство"),
        ("Necklace.Model.exists_model", "Модель: компактности мало")]
COLS = [("примитивные\nкопии", ("MLC.Bd.primitive_sizes₁", "MLC.theorem31_min"), BAD), ("сателлиты", ("MLC.Wr.sizeW",), BAD), ("нейтральные\nциклы", ("MLC.Quad.prop_9_2",), BAD),
        ("жёсткость\n(Курик)", ("MLC.waveBd", "MLC.Free.waveBd"), COPY), ("другой код\nКурика", ("external/MLC",), COPY)]


def read(path):
    out, cur = {}, None
    for line in open(path):
        if line.startswith("MLC."):
            cur = out.setdefault(line.strip()[4:], {"uses": set(), "lines": 0})
        elif cur is not None and line.startswith("  uses "):
            cur["uses"].add(line.split()[1])
        elif cur is not None and line.strip().startswith("external/MLC"):
            cur["uses"].add("external/MLC")
            cur["lines"] = int(line.split(",")[-1].split()[0])
    return out


def box(ax, x, y, w, h, head, body, col, size=12):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0,rounding_size=1.1", fc=SOFT[col], ec=col, lw=1.8))
    ax.text(x + 1.8, y + h - 3, head, fontsize=size, weight="bold", va="center", color=INK if col == MUT else col)
    ax.text(x + 1.8, y + (h - 5.4) / 2 + .2, body, fontsize=10.6, va="center", linespacing=1.4)


def first(pdf):
    f = page("От чего ещё зависит NS", "Красное: взято у Ясвала. Синее: код Курика без Ясвала. Зелёное: наше")
    ax = canvas(f)
    box(ax, 47, 68, 47, 12, "NS ⇔ MLC", "доказано в Lean вместе с внешними частями", COPY, 14)
    box(ax, 5, 42, 40, 15, "1. Примитивные копии", "|x − a| ≤ C · r\nв глубине: линейное усиление", BAD)
    box(ax, 50.5, 42, 40, 15, "2. Сателлиты", "размер на рекордах периода;\nдо Ясвала случай был открыт", BAD)
    box(ax, 96, 42, 40, 15, "3. Нейтральные циклы", "скрытая зависимость:\nубрана 27 декабря", OK)
    for x, y in ((25, 58), (70.5, 58), (116, 58)):
        arrow(ax, (x, y), (70.5 + (x - 70.5) * .35, 67.4), BAD)
    ax.text(5, 36.3, "Чем заменяем", fontsize=13, weight="bold")
    box(ax, 5, 18, 40, 15, "Covering Lemma, затем Кан", "для полуплоскости в Lean,\nдальше частные случаи", OK)
    box(ax, 50.5, 18, 40, 15, "Готового пути нет", "открытая задача 4.3 в обзоре Дудко", MUT)
    box(ax, 96, 18, 40, 15, "Факт Дуади и Хаббарда", "передоказан у нас;\n472 утверждения пересобраны", OK)
    for x in (25, 70.5, 116):
        arrow(ax, (x, 33.4), (x, 41.4), MUT, lw=1.4)
    ax.text(5, 9.5, "Совсем без Ясвала и Курика: NS ⇒ MLC для копий, заданных лучами, и DetachedLink ⇔ MLC.\\nСамо сжатие копий без оценок пока не доказано.".replace("\\n", "\n"), fontsize=11.5, va="center", linespacing=1.5)
    pdf.savefig(f)
    plt.close(f)


def second(pdf, data):
    f = page("Какая теорема от чего зависит", "Проверено по самим доказательствам: полный список использованных утверждений (scripts/proof_size.lean)")
    ax = canvas(f)
    xs = [62 + 12.6 * k for k in range(5)]
    ax.text((xs[0] + xs[2]) / 2, 81, "Ясвал", fontsize=12.5, weight="bold", color=BAD, ha="center")
    ax.text((xs[3] + xs[4]) / 2, 81, "Курик", fontsize=12.5, weight="bold", color=COPY, ha="center")
    ax.plot([xs[0] - 5, xs[2] + 5], [79.2] * 2, color=BAD, lw=1.4)
    ax.plot([xs[3] - 5, xs[4] + 5], [79.2] * 2, color=COPY, lw=1.4)
    for x, (t, _, c) in zip(xs, COLS):
        ax.text(x, 75.5, t, fontsize=10.3, ha="center", va="center", linespacing=1.25)
    ax.text(129, 75.5, "строк\nКурика", fontsize=10.3, ha="center", va="center", linespacing=1.25)
    y = 67.5
    for name, title in ROWS:
        d = data[name]
        free = not d["uses"] & {k for _, ks, _ in COLS for k in ks}
        ax.add_patch(FancyBboxPatch((4, y - 2.0), 133, 4.0, boxstyle="round,pad=0,rounding_size=.8", fc=SOFT[OK] if free else "#ffffff", ec="none"))
        ax.text(6, y, title, fontsize=11.8, va="center", weight="bold" if free else "normal")
        for x, (_, ks, c) in zip(xs, COLS):
            if d["uses"] & set(ks):
                ax.plot(x, y, "o", color=c, ms=12)
            else:
                ax.plot(x, y, "o", mfc="none", mec=REST, ms=9)
        ax.text(129, y, f"{d['lines']:,}".replace(",", " ") if d["lines"] else "0", fontsize=11, ha="center", va="center", color=INK if d["lines"] else OK, weight="normal" if d["lines"] else "bold")
        ax.plot([4, 137], [y - 2.17] * 2, color=REST, lw=.8)
        y -= 4.34
    ax.text(6, 4.6, "Закрашенный кружок: зависит. Зелёные строки не зависят ни от Ясвала, ни от Курика.\n«Нейтральные циклы» остались только там, где берутся сами оценки размера. Мелкий остаток: под NS ⇔ MLC ещё 19 объявлений\nКурика ссылаются на тексты Ясвала. Это определения, короткие классические леммы и карты сателлитных компонент.", fontsize=11.3, va="center", linespacing=1.5)
    pdf.savefig(f)
    plt.close(f)


def third(pdf):
    f = page("Скрытая зависимость: как она проникала и как убрана", "Утверждение 9.2 из препринта Ясвала о почти нейтральных циклах (prop_9_2)")
    ax = canvas(f)
    box(ax, 6, 62, 38, 14, "prop_9_2 (Ясвал)", "радиус один и тот же\nдля всех периодов", BAD)
    box(ax, 56, 69, 34, 9.5, "exists_sheet", "", COPY)
    box(ax, 56, 56, 34, 9.5, "word_of_par", "", COPY)
    ax.text(58, 71.2, "параметр как функция множителя", fontsize=10, va="center")
    ax.text(58, 58.2, "парабола = корень копии", fontsize=9.6, va="center")
    arrow(ax, (44.6, 70.5), (55.4, 73.5), BAD)
    arrow(ax, (44.6, 67), (55.4, 61), BAD)
    box(ax, 101, 69, 34, 9.5, "Определение копий", "", COPY)
    box(ax, 101, 56, 34, 9.5, "Фибры, перенормировки", "", COPY)
    ax.text(103, 71.2, "T, а с ним и вся линия NS", fontsize=10, va="center")
    ax.text(103, 58.2, "NS ⇒ MLC, finite_large, жёсткость", fontsize=10, va="center")
    for y in (73.7, 60.7):
        arrow(ax, (90.6, y), (100.4, y), COPY)
    ax.text(6, 48.5, "Что этим двум леммам нужно на самом деле", fontsize=13.5, weight="bold", color=OK)
    ax.add_patch(FancyBboxPatch((6, 31.5), 129, 13, boxstyle="round,pad=0,rounding_size=1.1", fc=SOFT[OK], ec=OK, lw=1.8))
    ax.text(8.5, 38, "Пусть у z² + c есть цикл с множителем l, |l| = 1, l ≠ 1. Тогда около l есть голоморфная взаимно\nоднозначная функция Ψ, Ψ(l) = c, и у z² + Ψ(λ) есть цикл того же периода с множителем λ.", fontsize=12, va="center", linespacing=1.55)
    ax.text(6, 25.5, "Радиус может зависеть от цикла, равномерность Ясвала здесь лишняя. Это факт Дуади и Хаббарда.", fontsize=11.5, va="center")
    ax.text(6, 18.5, "Что сделано", fontsize=13, weight="bold", va="center")
    ax.text(6, 10, "1. Факт доказан в Lean (Transversality, NeutralCharts).     2. На нём передоказаны exists_sheet и word_of_par.\n3. Программа пересобрала 472 утверждения, которые от них зависят; каждое снова проверено ядром Lean.", fontsize=11.5, va="center", linespacing=1.55)
    ax.text(135, 18.5, "Состояние: убрана", fontsize=12.5, weight="bold", color=OK, va="center", ha="right")
    pdf.savefig(f)
    plt.close(f)


if __name__ == "__main__":
    data = read(sys.argv[1])
    with PdfPages(sys.argv[2], metadata={"Title": "Оставшиеся зависимости NS", "CreationDate": None}) as pdf:
        first(pdf)
        second(pdf, data)
        third(pdf)
