#!/usr/bin/env python3
"""The tower of the `1/q` bulb, slice by slice.

The tower `z^1, z^2, ...` of the iterated tuning of a window `1/q` converges to the point `Z`, and
`z^j - Z` is a geometric series `A rho^j`. The slice `j` is the picture of the parameter plane in
the square of half-side `base * |rho|^j` around `Z`, turned by `j * arg rho`: it shows the set
`(M - Z) / rho^j` in the window of the first slice. If the set were self-similar at `Z`, all the
slices would be equal; the centers `z^{i}` that a slice contains lie at the same places of the
slices up to the error of the geometric series, and the differences between the slices show how far
the tuning is from a similarity.

**Reach.** A slice at the level `j` has the half-width `0.13 |rho|^j`: `1.2e-6` at `j = 5`, `1.2e-10` at `j = 9`
for `q = 3`. Two things limit how far the slices can be computed here.

* *Iterations.* A point of the window around `Z` that is outside `M` escapes only after about `P_j` times the
  escape time of its straightened parameter, with `P_j = q^j` the period of the tuning. To see the exterior
  of the window to the depth of 40 base iterations one needs `40 q^j` iterations per pixel: `1e4` at `j = 5`,
  `8e5` at `j = 9`, `2e6` at `j = 10`, `1.4e8` at `j = 14`. The cost grows like `3^j` (the pixels per side are
  reduced to compensate: 1400, 900, 600, 450, 360 from `j = 5` to `9`), so the slices stop at `j = 9` here.
  A slice with fewer iterations is dark, which is the interior's color: it would look like a silent picture.
* *Precision.* The center `Z` comes from `necklace_deep.py` (centers up to the period `q^15`, 60 digits;
  `Z_k` converges by a factor `0.0098` per level), good to `1e-27`. The iteration in double precision tells
  pixels apart down to a half-width of about `1e-12`, in long double (64-bit mantissa) to about `1e-15`; beyond
  that a perturbation method with arbitrary-precision reference orbits is needed.

The renderer is the one of `typology.render_fragment` (distance estimate at the boundary, banded
exterior, dark interior) with two changes for the depth: the rows are split over processes, and the
orbits that settle on an attracting cycle (Brent's test) leave the iteration. The images are numerical
illustrations: no Lean statement uses them.

    python3 scripts/necklace_slices.py [--levels 10] [--out docs/slices] [--workers 8]

writes `slice_<j>.svg` (with the raster embedded), `stack3d.svg`, `slices_table.tex` and `slices.json`.
The Makefile target `slices` exports them to PDF. A slice is rendered again only when its parameters
change.
"""
from __future__ import annotations

import argparse
import base64
import cmath
import hashlib
import json
import math
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

from necklace import COLORS
from plane import Panel, note, svg_open
from typology import _png_rgb, _shade

BASE = 0.13  # half-side of the slice 0, as in the zoom figure of the report
DEFAULT_HP = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "docs", "necklace", "tower_hp.json")


def plan(j: int) -> tuple[int, str, int]:
    """Pixels per side, arithmetic and iteration cap of the slice `j`: `3000 + 1500 j` iterations up to the
    level 5, then `40 q^j` (`q = 3`), with the pixels per side reduced to keep the time bounded."""
    if j <= 5:
        return 1400, "double", 3000 + 1500 * j
    sizes = {6: 900, 7: 600, 8: 450, 9: 360}
    if j not in sizes:
        raise SystemExit(f"the slice {j} is beyond the reach of this script (see the docstring)")
    return sizes[j], "double", 40 * 3 ** j


class Tower:
    """The high-precision tower read from `tower_hp.json` (strings of 55 digits)."""

    def __init__(self, path: str):
        import mpmath as mp

        mp.mp.dps = 60
        self.mp = mp
        with open(path, encoding="utf-8") as handle:
            data = json.load(handle)
        self.q = data["q"]
        self.levels = data["levels"]
        self.centres = [mp.mpc(mp.mpf(a), mp.mpf(b)) for a, b in data["centres"]]
        self.limit = mp.mpc(mp.mpf(data["limit"][0]), mp.mpf(data["limit"][1]))
        self.limit_str = data["limit"]
        self.rho = (self.centres[-1] - self.centres[-2]) / (self.centres[-2] - self.centres[-3])

    def frame(self, i: int, j: int) -> complex:
        """The place of the center `z^i` in the frame of the slice `j`: `(z^i - Z) / (base rho^j)`."""
        t = (self.centres[i] - self.limit) / (BASE * self.rho**j)
        return complex(float(t.real), float(t.imag))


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
                count[r, k] = n + 1 - np.log2(np.log(modulus)).astype(float)
                slope = np.abs(dd[gone])
                dist[r, k] = np.where(np.isfinite(slope) & (slope > 0),
                                      0.5 * modulus * np.log(modulus) / slope, 0.0).astype(float)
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


def render(tower: Tower, j: int, size: int, arithmetic: str, max_iter: int, workers: int) -> np.ndarray:
    half = BASE * float(abs(tower.rho)) ** j
    rotation = j * cmath.phase(complex(tower.rho))
    centre = complex(float(tower.limit.real), float(tower.limit.imag))
    u = np.linspace(-1.0, 1.0, size)
    v = np.linspace(1.0, -1.0, size)
    turn = half * cmath.exp(1j * rotation)
    c = centre + turn * (u[None, :] + 1j * v[:, None])
    bands = np.array_split(np.arange(size), max(1, workers * 4))
    jobs = [(c[b[0]: b[-1] + 1], max_iter) for b in bands if len(b)]
    with Pool(workers) as pool:
        parts = pool.map(_band, jobs)
    count = np.concatenate([p[0] for p in parts])
    dist = np.concatenate([p[1] for p in parts])
    dark = np.concatenate([p[2] for p in parts])
    return _shade(count, dist, dark, 2.0 * half / size)


class FramePanel(Panel):
    """A panel whose overlay coordinates are the normalized ones of the slice frame, `t = (c - Z) / (base rho^j)`,
    in `[-1, 1]^2`: the points of the deep slices are known only as differences of high-precision numbers."""

    def xy(self, t: complex) -> tuple[float, float]:
        return (self.x0 + (t.real + 1.0) / 2.0 * self.size, self.y0 + (1.0 - t.imag) / 2.0 * self.size)


def slice_svg(j: int, png: bytes, tower: Tower, size: int, arithmetic: str) -> str:
    half = BASE * float(abs(tower.rho)) ** j
    rotation = j * cmath.phase(complex(tower.rho))
    panel = FramePanel(0j, 1.0, size, png, 0.0, 0.0, 0.0)
    k = max(1, size // 70)
    out = [svg_open(size, size, f"Slice {j} of the tower of the 1/{tower.q} bulb"), panel.image()]
    for i in range(1, len(tower.centres)):
        t = tower.frame(i, j)
        if abs(t) < 1.4 and i <= j + 3:  # the later centers crowd the point Z
            out.append(panel.points([t], COLORS[3], 1.2 * k))
            out.append(panel.label(t, f"$z^{{{i}}}$", dx=2.2 * k, dy=-1.6 * k, color=COLORS[3], size=2.6 * k))
    out.append(panel.star(0j, COLORS[3], 1.6 * k))
    out.append(panel.label(0j, f"$Z_{tower.q}$", dx=2.4 * k, dy=3.8 * k, color=COLORS[3], size=2.9 * k))
    out.append(note(1.6 * k, 3.6 * k, rf"slice {j}: $(M - Z_{tower.q})/\rho^{{{j}}}$", 2.9 * k))
    out.append(note(1.6 * k, 6.9 * k,
                    f"half-width {half:.3e}, turn {math.degrees(rotation) % 360:.1f}° (mod 360), "
                    f"{size} px, {arithmetic}", 2.4 * k))
    out.append("</svg>")
    return "".join(out)


def _resample(tex: np.ndarray, side: int) -> np.ndarray:
    idx = np.linspace(0, tex.shape[0] - 1, side).round().astype(int)
    return tex[np.ix_(idx, idx)]


def stack_png(textures: list[np.ndarray], tilt_deg: float = 58.0, width: int = 1500,
              height: int = 3200, gap: float = 1.08, alpha: float = 0.9) -> tuple[bytes, list[tuple[float, float]]]:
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


def stack_svg(png: bytes, anchors: list[tuple[float, float]], width: int, height: int, tower: Tower) -> str:
    k = max(1, width // 75)
    uri = "data:image/png;base64," + base64.b64encode(png).decode("ascii")
    out = [svg_open(width, height, f"The tower of the 1/{tower.q} bulb as a stack of slices"),
           f'<image x="0" y="0" width="{width}" height="{height}" xlink:href="{uri}"/>',
           f'<polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x, y in anchors)}" fill="none" '
           f'stroke="{COLORS[3]}" stroke-width="{0.35 * k:.1f}" stroke-dasharray="{k} {k}"/>']
    for j, (x, y) in enumerate(anchors):
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{0.55 * k:.1f}" fill="{COLORS[3]}"/>')
        out.append(note(x + 27 * k, y + 0.8 * k, rf"$j={j}$", 3.4 * k))
    out.append(note(1.6 * k, 4.0 * k, rf"Tower of the $1/{tower.q}$ bulb: slices $(M - Z_{tower.q})/\rho^j$", 3.2 * k))
    out.append("</svg>")
    return "".join(out)


def table_rows(tower: Tower, levels: int, plans: list[tuple[int, str, int]]) -> list[dict]:
    """Where the centers sit in the slices: `(z^i - Z) / (base rho^j)` for the visible ones. If the series
    were exactly geometric the slice `j` would show `z^{j+1}` and `z^{j+2}` at the same places for all `j`."""
    rows = []
    for j in range(levels):
        half = BASE * float(abs(tower.rho)) ** j
        entry = {"j": j, "half_width": half, "turn_deg": math.degrees(j * cmath.phase(complex(tower.rho))) % 360,
                 "size": plans[j][0], "arithmetic": plans[j][1], "max_iter": plans[j][2], "centres": []}
        for i in range(1, len(tower.centres)):
            t = tower.frame(i, j)
            if abs(t) < 1.4:
                entry["centres"].append({"i": i, "re": t.real, "im": t.imag})
        rows.append(entry)
    return rows


def table_tex(rows: list[dict]) -> str:
    """The tabular of the report: the half-width, the pixels and the arithmetic, and the places of
    `z^{j+1}` and `z^{j+2}` (in the frame of the slice)."""
    head = ("\\begin{tabular}{@{}rrrrrll@{}}\n  \\toprule\n  $j$ & half-width & turn ($^\\circ$) & pixels & "
            "arithmetic & $z^{j+1}$ & $z^{j+2}$ \\\\\n  \\midrule\n")
    lines = []
    for row in rows:
        mant, exp = f"{row['half_width']:.3e}".split("e")
        width = f"{mant}\\cdot10^{{{int(exp)}}}"
        by_index = {c["i"]: c for c in row["centres"]}
        cells = []
        for i in (row["j"] + 1, row["j"] + 2):
            c = by_index.get(i)
            cells.append("" if c is None else f"${c['re']:+.5f}\\,{c['im']:+.5f}\\,i$")
        lines.append(f"  ${row['j']}$ & ${width}$ & ${row['turn_deg']:.1f}$ & {row['size']} & {row['arithmetic']} & "
                     f"{cells[0]} & {cells[1]} \\\\")
    return head + "\n".join(lines) + "\n  \\bottomrule\n\\end{tabular}\n"


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--levels", type=int, default=10, help="number of slices (at most 10)")
    ap.add_argument("--hp", default=DEFAULT_HP, help="the high-precision tower of necklace_deep.py")
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) // 2 - 1))
    ap.add_argument("--out", default="docs/slices")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--only", type=int, default=None, help="render this slice only")
    args = ap.parse_args(argv)

    tower = Tower(args.hp)
    if args.levels > tower.levels + 1:  # the slice j shows z^{j+1}, which needs the level j + 1
        raise SystemExit(f"the tower has {tower.levels} levels; at most {tower.levels + 1} slices")
    os.makedirs(args.out, exist_ok=True)
    plans = [plan(j) for j in range(args.levels)]
    textures = []
    for j in range(args.levels):
        if args.only is not None and j != args.only:
            textures.append(None)
            continue
        size, arithmetic, max_iter = plans[j]
        key = hashlib.sha1(json.dumps([tower.q, j, size, arithmetic, max_iter,
                                       [s[:28] for s in tower.limit_str], f"{float(abs(tower.rho)):.12f}",
                                       BASE]).encode()).hexdigest()[:16]
        raster = os.path.join(args.out, f"slice_{j}.rgb.npy")
        keyfile = os.path.join(args.out, f"slice_{j}.key")
        if not args.force and os.path.exists(raster) and os.path.exists(keyfile) and open(keyfile).read() == key:
            rgb = np.load(raster)
            print(f"slice {j}: cached", file=sys.stderr)
        else:
            t0 = time.time()
            rgb = render(tower, j, size, arithmetic, max_iter, args.workers)
            np.save(raster, rgb)
            open(keyfile, "w").write(key)
            print(f"slice {j}: {size} px, {arithmetic}, max_iter {max_iter}, {time.time() - t0:.0f} s", file=sys.stderr)
        textures.append(rgb)
        with open(os.path.join(args.out, f"slice_{j}.svg"), "w", encoding="utf-8") as handle:
            handle.write(slice_svg(j, _png_rgb(rgb, 4), tower, size, arithmetic))
    if all(t is not None for t in textures):
        small = [_resample(t, 360) for t in textures]
        png, anchors = stack_png(small)
        with open(os.path.join(args.out, "stack3d.svg"), "w", encoding="utf-8") as handle:
            handle.write(stack_svg(png, anchors, 1500, 3200, tower))
    rows = table_rows(tower, args.levels, plans)
    with open(os.path.join(args.out, "slices_table.tex"), "w", encoding="utf-8") as handle:
        handle.write(table_tex(rows))
    info = {"q": tower.q, "abs_rho": float(abs(tower.rho)), "arg_rho_deg": math.degrees(cmath.phase(complex(tower.rho))),
            "base": BASE, "slices": rows}
    with open(os.path.join(args.out, "slices.json"), "w", encoding="utf-8") as handle:
        json.dump(info, handle, indent=1)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
