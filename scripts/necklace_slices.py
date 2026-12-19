#!/usr/bin/env python3
"""The tower of the `1/q` bulb, slice by slice.

The tower `z^1, z^2, ...` of the iterated tuning of a window `1/q` converges to the point `Z`, and
`z^j - Z` is a geometric series `A rho^j`. The slice `j` is the picture of the parameter plane in
the square of half-side `base * |rho|^j` around `Z`, turned by `j * arg rho`: it shows the set
`(M - Z) / rho^j` in the window of the first slice. If the set were self-similar at `Z`, all the
slices would be equal; the centers `z^{j+1}`, `z^{j+2}` that the slice contains lie at the same
places of the slices up to the error of the geometric series, and the differences between the
slices show how far the tuning is from a similarity.

The renderer is the one of `typology.render_fragment` (distance estimate at the boundary, banded
exterior, dark interior) with two changes for the depth: the rows are split over processes, and
the orbits that settle on an attracting cycle (Brent's test) leave the iteration, since the
interior of the copies at this depth would otherwise cost `max_iter` steps per pixel. The images
are numerical illustrations: no Lean statement uses them.

    python3 scripts/necklace_slices.py [--q 3] [--levels 6] [--size 1400] [--out docs/slices]

writes `slice_<j>.svg` (with the raster embedded), `stack3d.svg` and `slices.json` (the table of
the slices). The Makefile target `slices` exports them to PDF. A slice is rendered again only when
its parameters change.
"""
from __future__ import annotations

import argparse
import cmath
import hashlib
import json
import math
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

from map_raster import encode_png
from necklace import COLORS, satellite_centre
from plane import Panel, note, svg_open
from typology import _png_rgb, _shade

BASE = 0.13  # half-side of the slice 0, as in the zoom figure of the report
MAX_PERIOD = 1000  # `centre_newton` loses double precision beyond this cycle length (see necklace_analytic)


def chain(q: int, levels: int) -> list[complex]:
    """The centers `z^0 = 0, z^1, ..., z^levels` of the iterated tuning of the window `1/q`."""
    if q**levels > MAX_PERIOD:
        raise SystemExit(f"q^levels = {q ** levels} exceeds {MAX_PERIOD}: double precision fails")
    centres, n = [0j], 1
    for _ in range(levels):
        c = satellite_centre(centres[-1], n, q)
        if c is None:
            raise SystemExit("a center was not found")
        centres.append(c)
        n *= q
    return centres


def limit_and_ratio(centres: list[complex]) -> tuple[complex, complex]:
    """`Z` (Aitken extrapolation of the last three centers) and the last ratio `rho`."""
    d1, d2 = centres[-2] - centres[-3], centres[-1] - centres[-2]
    return centres[-3] - d1 * d1 / (d2 - d1), d2 / d1


def _band(args):
    c, max_iter = args
    z = np.zeros_like(c)
    dz = np.zeros_like(c)
    count = np.full(c.shape, -1.0)
    dist = np.zeros(c.shape)
    alive = np.ones(c.shape, dtype=bool)
    dark = np.zeros(c.shape, dtype=bool)
    ref = np.zeros_like(c)
    checkpoint = 1
    with np.errstate(all="ignore"):
        for n in range(max_iter):
            rows, cols = np.nonzero(alive)
            if rows.size == 0:
                break
            zz, dd, cc = z[rows, cols], dz[rows, cols], c[rows, cols]
            dd = 2.0 * zz * dd + 1.0
            zz = zz * zz + cc
            z[rows, cols], dz[rows, cols] = zz, dd
            gone = np.abs(zz) > 1e6
            if gone.any():
                r, k = rows[gone], cols[gone]
                modulus = np.abs(zz[gone])
                count[r, k] = n + 1 - np.log2(np.log(modulus))
                slope = np.abs(dd[gone])
                dist[r, k] = np.where(np.isfinite(slope) & (slope > 0),
                                      0.5 * modulus * np.log(modulus) / slope, 0.0)
                alive[r, k] = False
            if n == checkpoint:  # Brent: the orbit point saved at the last power of two
                ref[rows, cols] = zz
                checkpoint *= 2
            elif n > 8:
                settled = (np.abs(zz - ref[rows, cols]) < 1e-12) & ~gone
                if settled.any():  # on an attracting cycle: dark, out of the iteration
                    alive[rows[settled], cols[settled]] = False
                    dark[rows[settled], cols[settled]] = True
    return count, dist, dark | alive


def render(center: complex, half: float, rotation: float, size: int, max_iter: int,
           workers: int) -> np.ndarray:
    u = np.linspace(-1.0, 1.0, size)
    v = np.linspace(1.0, -1.0, size)
    turn = half * cmath.exp(1j * rotation)
    c = center + turn * (u[None, :] + 1j * v[:, None])
    bands = np.array_split(np.arange(size), max(1, workers * 4))
    jobs = [(c[b[0]: b[-1] + 1], max_iter) for b in bands if len(b)]
    with Pool(workers) as pool:
        parts = pool.map(_band, jobs)
    count = np.concatenate([p[0] for p in parts])
    dist = np.concatenate([p[1] for p in parts])
    active = np.concatenate([p[2] for p in parts])
    return _shade(count, dist, active, 2.0 * half / size)


def slice_svg(j: int, png: bytes, centres: list[complex], limit: complex, rho: complex, size: int,
              q: int, base: float) -> str:
    half = base * abs(rho) ** j
    rotation = j * cmath.phase(rho)
    panel = Panel(limit, half, size, png, 0.0, 0.0, rotation)
    k = max(1, size // 70)
    out = [svg_open(size, size, f"Slice {j} of the tower of the 1/{q} bulb"), panel.image()]
    visible = [(i, centres[i]) for i in range(1, len(centres)) if abs(centres[i] - limit) < 1.4 * half]
    for i, c in visible:
        out.append(panel.points([c], COLORS[3], 1.2 * k))
        out.append(panel.label(c, f"$z^{i}$", dx=2.2 * k, dy=-1.6 * k, color=COLORS[3], size=2.6 * k))
    out.append(panel.star(limit, COLORS[3], 1.6 * k))
    out.append(panel.label(limit, f"$Z_{q}$", dx=2.4 * k, dy=3.8 * k, color=COLORS[3], size=2.9 * k))
    out.append(note(1.6 * k, 3.6 * k, rf"slice {j}: $(M - Z_{q})/\rho^{{{j}}}$", 2.9 * k))
    out.append(note(1.6 * k, 6.9 * k, rf"half-width {half:.3e}, turn {math.degrees(rotation):+.1f}°",
                    2.4 * k))
    out.append("</svg>")
    return "".join(out)


def stack_png(textures: list[np.ndarray], tilt_deg: float = 58.0, width: int = 1500,
              height: int = 1500, gap: float = 1.08, alpha: float = 0.9) -> tuple[bytes, list[tuple[float, float]]]:
    """The slices as parallel squares stacked along a vertical axis, seen from above at the angle
    `tilt`: the orthographic image of the planes `(u, v, h_j)` is `(u, v cos t + h_j sin t)`. The
    planes are drawn from the back to the front with some transparency. Returns the PNG and the
    image coordinates `(x, y)` of the point `u = v = 0` of every plane (the points over `Z`)."""
    t = math.radians(tilt_deg)
    levels = len(textures)
    hs = [gap * j for j in range(levels)]
    top = max(hs) * math.sin(t) + math.cos(t) + 0.15
    bottom = -math.cos(t) - 0.15
    scale = min(width / 3.3, height / (top - bottom))
    xs = (np.arange(width) - width / 2) / scale
    ys = top - (np.arange(height) + 0.5) / scale
    canvas = np.zeros((height, width, 3))
    canvas[:] = (11, 18, 32)
    for j in reversed(range(levels)):  # the planes at greater height are in the back
        tex = textures[j]
        n = tex.shape[0]
        u = xs[None, :] + 0.0 * ys[:, None]
        v = (ys[:, None] - hs[j] * math.sin(t)) / math.cos(t) + 0.0 * xs[None, :]
        inside = (np.abs(u) <= 1.0) & (np.abs(v) <= 1.0)
        col = np.clip(((u + 1.0) / 2.0 * (n - 1)).round().astype(int), 0, n - 1)
        row = np.clip(((1.0 - v) / 2.0 * (n - 1)).round().astype(int), 0, n - 1)
        sample = tex[row, col].astype(float)
        edge = inside & ((np.abs(u) > 0.994) | (np.abs(v) > 0.994))
        sample[edge] = (230, 237, 243)
        canvas[inside] = canvas[inside] * (1 - alpha) + sample[inside] * alpha
    anchors = [(width / 2, (top - hs[j] * math.sin(t)) * scale) for j in range(levels)]
    return _png_rgb(np.clip(canvas, 0, 255).astype(np.uint8), 4), anchors


def stack_svg(png: bytes, anchors: list[tuple[float, float]], width: int, height: int, q: int,
              rho: complex, base: float) -> str:
    import base64

    k = max(1, width // 75)
    uri = "data:image/png;base64," + base64.b64encode(png).decode("ascii")
    out = [svg_open(width, height, f"The tower of the 1/{q} bulb as a stack of slices"),
           f'<image x="0" y="0" width="{width}" height="{height}" xlink:href="{uri}"/>',
           f'<polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x, y in anchors)}" fill="none" '
           f'stroke="{COLORS[3]}" stroke-width="{0.35 * k:.1f}" stroke-dasharray="{k} {k}"/>']
    for j, (x, y) in enumerate(anchors):
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{0.55 * k:.1f}" fill="{COLORS[3]}"/>')
        out.append(note(x + 27 * k, y + 0.8 * k, rf"$j={j}$", 3.4 * k))
    out.append(note(1.6 * k, 4.0 * k, rf"Tower of the $1/{q}$ bulb: slices $(M - Z_{q})/\rho^j$",
                    3.2 * k))
    out.append("</svg>")
    return "".join(out)


def table(centres: list[complex], limit: complex, rho: complex, levels: int, base: float) -> list[dict]:
    """Where the centers sit in the slices: `(z^i - Z) / (base rho^j)` for the visible ones. If
    the series were exactly geometric the slice `j` would show `z^{j+1}` and `z^{j+2}` at the
    same normalized places for all `j`."""
    rows = []
    for j in range(levels):
        half = base * abs(rho) ** j
        entry = {"j": j, "half_width": half, "turn_deg": math.degrees(j * cmath.phase(rho)),
                 "centres": []}
        for i in range(1, len(centres)):
            w = (centres[i] - limit) / (base * rho**j)  # the slice's own frame (turned and scaled)
            if abs(w) < 1.4:
                entry["centres"].append({"i": i, "period": None, "re": w.real, "im": w.imag})
        rows.append(entry)
    return rows


def table_tex(rows: list[dict], q: int) -> str:
    """The rows of the table of the slices for the report: the half-width, the turn, and the
    normalized places `(z^i - Z)/(base rho^j)` of the centers `z^{j+1}, z^{j+2}, z^{j+3}`."""
    lines = []
    for row in rows:
        cells = [f"{row['j']}", f"{row['half_width']:.3e}".replace("e-0", r"\cdot10^{-").replace("e-", r"\cdot10^{-") + "}",
                 f"{row['turn_deg']:+.1f}"]
        by_index = {c["i"]: c for c in row["centres"]}
        for i in (row["j"] + 1, row["j"] + 2, row["j"] + 3):
            c = by_index.get(i)
            cells.append("" if c is None else f"{c['re']:+.3f}\\,{c['im']:+.3f}\\,i")
        lines.append("  \\(" + "\\) & \\(".join(cells[:3]) + "\\) & " +
                     " & ".join(("\\(" + c + "\\)") if c else "" for c in cells[3:]) + " \\\\")
    head = ("\\begin{tabular}{@{}rrrrrr@{}}\n  \\toprule\n  $j$ & half-width & turn ($^\\circ$) & $z^{j+1}$ & $z^{j+2}$ "
            "& $z^{j+3}$ \\\\\n  \\midrule\n")
    return head + "\n".join(lines) + "\n  \\bottomrule\n\\end{tabular}\n"


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--q", type=int, default=3)
    ap.add_argument("--levels", type=int, default=6, help="number of slices (and of the centers)")
    ap.add_argument("--size", type=int, default=1400)
    ap.add_argument("--max-iter", type=int, default=0, help="0: 2500 + 2500 j for the slice j")
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    ap.add_argument("--out", default="docs/slices")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--only", type=int, default=None, help="render this slice only")
    args = ap.parse_args(argv)

    os.makedirs(args.out, exist_ok=True)
    centres = chain(args.q, args.levels)
    limit, rho = limit_and_ratio(centres)
    textures = []
    for j in range(args.levels):
        if args.only is not None and j != args.only:
            textures.append(None)
            continue
        half = BASE * abs(rho) ** j
        rotation = j * cmath.phase(rho)
        max_iter = args.max_iter or 2500 + 2500 * j
        key = hashlib.sha1(json.dumps([args.q, j, args.size, max_iter, repr(limit), repr(rho),
                                       BASE]).encode()).hexdigest()[:16]
        raster = os.path.join(args.out, f"slice_{j}.rgb.npy")
        keyfile = os.path.join(args.out, f"slice_{j}.key")
        if not args.force and os.path.exists(raster) and os.path.exists(keyfile) \
                and open(keyfile).read() == key:
            rgb = np.load(raster)
            print(f"slice {j}: cached", file=sys.stderr)
        else:
            t0 = time.time()
            rgb = render(limit, half, rotation, args.size, max_iter, args.workers)
            np.save(raster, rgb)
            open(keyfile, "w").write(key)
            print(f"slice {j}: half-width {half:.3e}, max_iter {max_iter}, "
                  f"{time.time() - t0:.0f} s", file=sys.stderr)
        textures.append(rgb)
        svg = slice_svg(j, _png_rgb(rgb, 4), centres, limit, rho, args.size, args.q, BASE)
        with open(os.path.join(args.out, f"slice_{j}.svg"), "w", encoding="utf-8") as handle:
            handle.write(svg)
    if all(t is not None for t in textures):
        small = [t[:: max(1, args.size // 400)][:, :: max(1, args.size // 400)] for t in textures]
        png, anchors = stack_png(small)
        with open(os.path.join(args.out, "stack3d.svg"), "w", encoding="utf-8") as handle:
            handle.write(stack_svg(png, anchors, 1500, 1500, args.q, rho, BASE))
    info = {"q": args.q, "limit": [limit.real, limit.imag], "rho": [rho.real, rho.imag],
            "abs_rho": abs(rho), "arg_rho_deg": math.degrees(cmath.phase(rho)), "base": BASE,
            "size": args.size, "slices": table(centres, limit, rho, args.levels, BASE),
            "centres": [[c.real, c.imag] for c in centres]}
    with open(os.path.join(args.out, "slices_table.tex"), "w", encoding="utf-8") as handle:
        handle.write(table_tex(info["slices"], args.q))
    with open(os.path.join(args.out, "slices.json"), "w", encoding="utf-8") as handle:
        json.dump(info, handle, indent=1)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
