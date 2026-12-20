"""Square windows of the parameter plane (`c`) and of the dynamical plane (`z`) as SVG panels.

A panel is a raster of the window (`typology.render_fragment`, `typology.julia_rgb`) with an
overlay in the coordinates of the plane: points, polygons, circles, rings, labels. The panels of one
figure share an SVG, so a window that does not fit in the figure is clipped by a `clipPath`
whose id is unique in the page. The rasters are numerical renderings and an illustration: no Lean
statement uses them.
"""

from __future__ import annotations

import base64
import cmath
import html
import itertools
import math

FONT = "Noto Sans, DejaVu Sans, sans-serif"
HALO = 'stroke="#0b1220" stroke-width="3" paint-order="stroke"'
_CLIPS = itertools.count(1)


def grid(center: complex, half: float, size: int, rotation: float = 0.0):
    """The points of the plane at the centres of the pixels of a window, as the array that the
    renderers iterate: the window is the square of half-side `half` around `center`, turned by
    `rotation`, with the imaginary axis upward."""
    import numpy as np

    u = np.linspace(-1.0, 1.0, size)
    v = np.linspace(1.0, -1.0, size)
    return center + half * np.exp(1j * rotation) * (u[None, :] + 1j * v[:, None])


def data_uri(png: bytes) -> str:
    return "data:image/png;base64," + base64.b64encode(png).decode("ascii")


class Panel:
    """A window of a plane drawn at `(x0, y0)` of an SVG, `size` pixels wide."""

    def __init__(self, center: complex, half: float, size: int, png: bytes, x0: float = 0.0,
                 y0: float = 0.0, rotation: float = 0.0):
        self.center, self.half, self.size = center, half, size
        self.x0, self.y0, self.rotation = x0, y0, rotation
        self.uri = data_uri(png)
        self.clip = f"pclip{next(_CLIPS)}"

    @property
    def scale(self) -> float:
        """Pixels per unit of the plane."""
        return self.size / (2 * self.half)

    def xy(self, w: complex) -> tuple[float, float]:
        d = (w - self.center) * cmath.exp(-1j * self.rotation)
        return (self.x0 + (d.real + self.half) * self.scale, self.y0 + (self.half - d.imag) * self.scale)

    def image(self) -> str:
        return (
            f'<clipPath id="{self.clip}"><rect x="{self.x0}" y="{self.y0}" width="{self.size}" '
            f'height="{self.size}"/></clipPath>'
            f'<image x="{self.x0}" y="{self.y0}" width="{self.size}" height="{self.size}" '
            f'xlink:href="{self.uri}"/>'  # SVG 1.1 form: the plain `href` of SVG 2 is dropped by older Inkscape
        )

    def clipped(self, body: str) -> str:
        """The overlay `body`, cut off at the border of the window."""
        return f'<g clip-path="url(#{self.clip})">{body}</g>'

    def points(self, cs, fill: str, r: float, opacity: float = 1.0) -> str:
        return "".join(
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}" fill-opacity="{opacity}"/>'
            for x, y in (self.xy(c) for c in cs)
        )

    def line(self, cs, color: str, width: float = 1.2, dash: str = "", opacity: float = 0.9,
             close: bool = False) -> str:
        pts = " ".join(f"{x:.1f},{y:.1f}" for x, y in (self.xy(c) for c in cs))
        tag = "polygon" if close else "polyline"
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        return (
            f'<{tag} points="{pts}" fill="none" stroke="{color}" stroke-width="{width}" '
            f'stroke-opacity="{opacity}" stroke-linejoin="round"{extra}/>'
        )

    def circle(self, center: complex, radius: float, color: str, width: float = 1.4,
               dash: str = "", opacity: float = 0.95, fill: str = "none",
               fill_opacity: float = 0.0) -> str:
        x, y = self.xy(center)
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        return (
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{radius * self.scale:.2f}" fill="{fill}" '
            f'fill-opacity="{fill_opacity}" stroke="{color}" stroke-width="{width}" '
            f'stroke-opacity="{opacity}"{extra}/>'
        )

    def ring(self, center: complex, inner: float, outer: float, fill: str, opacity: float = 0.25,
             stroke: str = "", width: float = 1.2) -> str:
        """The round annulus `inner < |z - center| < outer`."""
        x, y = self.xy(center)
        ro, ri = outer * self.scale, inner * self.scale
        path = (
            f"M{x - ro:.2f},{y:.2f}a{ro:.2f},{ro:.2f} 0 1,0 {2 * ro:.2f},0a{ro:.2f},{ro:.2f} 0 1,0 "
            f"{-2 * ro:.2f},0ZM{x - ri:.2f},{y:.2f}a{ri:.2f},{ri:.2f} 0 1,0 {2 * ri:.2f},0a"
            f"{ri:.2f},{ri:.2f} 0 1,0 {-2 * ri:.2f},0Z"
        )
        edge = f' stroke="{stroke}" stroke-width="{width}"' if stroke else ""
        return f'<path d="{path}" fill="{fill}" fill-opacity="{opacity}" fill-rule="evenodd"{edge}/>'

    def region(self, loops, fill: str, opacity: float = 0.25, stroke: str = "",
               width: float = 1.2) -> str:
        """The region between closed curves (even-odd rule): `loops` is a list of lists of points."""
        path = ""
        for loop in loops:
            pts = [self.xy(c) for c in loop]
            path += "M" + "L".join(f"{x:.1f},{y:.1f}" for x, y in pts) + "Z"
        edge = f' stroke="{stroke}" stroke-width="{width}"' if stroke else ""
        return f'<path d="{path}" fill="{fill}" fill-opacity="{opacity}" fill-rule="evenodd"{edge}/>'

    def star(self, c: complex, color: str, r: float = 6.5) -> str:
        x, y = self.xy(c)
        return (
            f'<path d="M{x:.1f},{y - r:.1f} L{x + r:.1f},{y:.1f} L{x:.1f},{y + r:.1f} '
            f'L{x - r:.1f},{y:.1f} Z" fill="{color}" stroke="#0b1220" stroke-width="1.2"/>'
        )

    def label(self, c: complex, text: str, dx: float = 9, dy: float = -8, color: str = "#fff",
              size: float = 15, anchor: str = "start") -> str:
        x, y = self.xy(c)
        return note(x + dx, y + dy, text, size, color, anchor)


def note(x: float, y: float, text: str, size: float = 14, color: str = "#e6edf3",
         anchor: str = "start") -> str:
    """A text with a dark halo, in the figure's pixels; `$...$` marks mathematics (`math_tspans`)."""
    return (
        f'<text x="{x:.1f}" y="{y:.1f}" fill="{color}" font-size="{size}" '
        f'text-anchor="{anchor}" font-family="{FONT}" {HALO}>{math_tspans(text, size)}</text>'
    )


_GREEK = {
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "epsilon": "ε", "varepsilon": "ε",
    "zeta": "ζ", "eta": "η", "theta": "θ", "kappa": "κ", "lambda": "λ", "mu": "μ", "nu": "ν",
    "xi": "ξ", "pi": "π", "rho": "ρ", "sigma": "σ", "tau": "τ", "phi": "φ", "varphi": "φ",
    "chi": "χ", "psi": "ψ", "omega": "ω", "Gamma": "Γ", "Delta": "Δ", "Theta": "Θ",
    "Lambda": "Λ", "Xi": "Ξ", "Pi": "Π", "Sigma": "Σ", "Phi": "Φ", "Psi": "Ψ", "Omega": "Ω",
}
_SYMBOLS = {
    "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥", "to": "→", "infty": "∞", "partial": "∂",
    "cdot": "·", "times": "×", "pm": "±", "in": "∈", "subset": "⊂", "subseteq": "⊆",
    "setminus": "∖", "cap": "∩", "cup": "∪", "approx": "≈", "neq": "≠", "ne": "≠",
    "ldots": "…", "dots": "…", "sim": "∼", "asymp": "≍", "Rightarrow": "⇒", "Leftarrow": "⇐",
    "iff": "⇔", "mapsto": "↦", "sum": "∑", "prod": "∏", "circ": "∘", "bullet": "•",
    "emptyset": "∅", "varnothing": "∅", "forall": "∀", "exists": "∃", "ll": "≪", "gg": "≫",
    "lesssim": "≲", "gtrsim": "≳", "cong": "≅", "equiv": "≡", "perp": "⊥", "nabla": "∇",
    "int": "∫", "oplus": "⊕", "otimes": "⊗", "wedge": "∧", "vee": "∨", "neg": "¬",
    "langle": "⟨", "rangle": "⟩", "ast": "∗", "dagger": "†", "prime": "′", "colon": ":",
    "bigcup": "⋃", "bigcap": "⋂", "ominus": "⊖", "supset": "⊃", "supseteq": "⊇",
    "supsetneq": "⊋", "subsetneq": "⊊", "ni": "∋",
}
_BLACKBOARD = {"R": "ℝ", "C": "ℂ", "N": "ℕ", "Z": "ℤ", "Q": "ℚ", "D": "𝔻", "H": "ℍ"}
_THIN = "\u2009"
_SPACED = {
    "le", "leq", "ge", "geq", "to", "in", "subset", "subseteq", "setminus", "cap", "cup",
    "approx", "neq", "ne", "sim", "asymp", "Rightarrow", "Leftarrow", "iff", "mapsto", "ll",
    "gg", "lesssim", "gtrsim", "cong", "equiv", "supset", "supseteq", "supsetneq", "subsetneq", "ni",
}
_UPRIGHT_WORDS = {
    "log", "exp", "arg", "diam", "dim", "mod", "min", "max", "sup", "inf", "Re", "Im", "lim",
    "area", "per", "id", "mult", "card",
}
_SUB_SHIFT, _SUP_SHIFT, _SCRIPT_SCALE = 0.22, -0.38, 0.72
# A run is `(text, shift, scale, italic)`: the baseline shift in units of the font size (down is
# positive), the font size relative to the text, and whether the letters are italic.
Run = tuple[str, float, float, bool]


def _argument(s: str, j: int) -> tuple[str, int]:
    """The argument of a command or a script that starts at `j`: a braced group or one token."""
    if j >= len(s):
        raise ValueError(f"missing argument in {s!r}")
    if s[j] == "{":
        depth = 0
        for k in range(j, len(s)):
            depth += (s[k] == "{") - (s[k] == "}")
            if depth == 0:
                return s[j + 1:k], k + 1
        raise ValueError(f"unbalanced braces in {s!r}")
    if s[j] == "\\":
        name = "".join(itertools.takewhile(str.isalpha, s[j + 1:]))
        return s[j:j + 1 + len(name)], j + 1 + len(name)
    return s[j], j + 1


def _math_runs(s: str, shift: float = 0.0, scale: float = 1.0) -> list[Run]:
    """The runs of a formula: letters are italic, commands name Greek letters, symbols and upright
    function names, `_` and `^` open a subscript and a superscript (nested scripts shrink further)."""
    out: list[Run] = []
    i = 0
    while i < len(s):
        ch = s[i]
        if ch in "_^":
            arg, i = _argument(s, i + 1)
            delta = (_SUB_SHIFT if ch == "_" else _SUP_SHIFT) * scale
            out.extend(_math_runs(arg, shift + delta, scale * _SCRIPT_SCALE))
        elif ch == "\\":
            name = "".join(itertools.takewhile(str.isalpha, s[i + 1:]))
            i += 1 + len(name)
            while name and i < len(s) and s[i] == " ":
                i += 1
            if name in ("overline", "bar"):
                arg, i = _argument(s, i)
                out.append(("".join(c + "\u0304" for c in arg), shift, scale, True))
            elif name in ("mathbb", "mathrm", "mathbf", "text", "operatorname"):
                arg, i = _argument(s, i)
                text = "".join(_BLACKBOARD.get(c, c) for c in arg) if name == "mathbb" else arg
                out.append((text, shift, scale, False))
            elif name in _GREEK:
                out.append((_GREEK[name], shift, scale, True))
            elif name in _SYMBOLS:
                symbol = _SYMBOLS[name]
                out.append((_THIN + symbol + _THIN if name in _SPACED else symbol, shift, scale, False))
            elif name in _UPRIGHT_WORDS:
                out.append((name, shift, scale, False))
            elif name == "":  # an escaped character such as `\%` or `\,`
                out.append((" " if s[i:i + 1] == "," else s[i:i + 1], shift, scale, False))
                i += 1
            else:
                raise ValueError(f"unknown command \\{name} in {s!r}")
        elif ch in "{} ":
            i += 1
        elif ch in "=<>":
            out.append((_THIN + ch + _THIN, shift, scale, False))
            i += 1
        elif ch == "-":
            out.append(("−", shift, scale, False))
            i += 1
        elif ch.isalpha():
            out.append((ch, shift, scale, True))
            i += 1
        else:
            out.append((ch, shift, scale, False))
            i += 1
    return out


def math_tspans(text: str, size: float) -> str:
    """The content of an SVG `<text>` of the font size `size` from a string in which `$...$` marks
    mathematics. A subscript or a superscript is a smaller `<tspan>` shifted by `dy`, and the next
    run shifts back: `dy` is standard SVG 1.1, which browsers and Inkscape both honour."""
    parts = text.split("$")
    if len(parts) % 2 == 0:
        raise ValueError(f"unbalanced $ in {text!r}")
    runs: list[Run] = []
    for k, part in enumerate(parts):
        if k % 2 == 1:
            runs.extend(_math_runs(part))
        elif part:
            runs.append((part, 0.0, 1.0, False))
    merged: list[Run] = []
    for t, shift, scale, italic in runs:
        if merged and merged[-1][1:] == (shift, scale, italic):
            merged[-1] = (merged[-1][0] + t, shift, scale, italic)
        else:
            merged.append((t, shift, scale, italic))
    out, current = [], 0.0
    for t, shift, scale, italic in merged:
        attrs = []
        if abs(shift - current) > 1e-9:
            attrs.append(f'dy="{(shift - current) * size:.2f}"')
            current = shift
        if scale != 1.0:
            attrs.append(f'font-size="{size * scale:.2f}"')
        if italic:
            attrs.append('font-style="italic"')
        body = html.escape(t, quote=False)
        out.append(f'<tspan {" ".join(attrs)}>{body}</tspan>' if attrs else body)
    return "".join(out)


XLINK_NS = ' xmlns:xlink="http://www.w3.org/1999/xlink"'
BACKGROUND = "#0b1220"


def svg_open(width: float, height: float, label: str, css: str = "nk-fig",
             xlink: bool = True) -> str:
    """The opening of a figure: the dark background is part of the figure, so that the light
    labels stay readable on a white page when a renderer drops the image; the namespace of
    `xlink:href` (the form of the images) is declared, as standalone files need it."""
    extra = XLINK_NS if xlink else ""
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg"{extra} viewBox="0 0 {width:g} {height:g}" '
        f'class="{css}" role="img" aria-label="{label}">'
        f'<rect width="{width:g}" height="{height:g}" fill="{BACKGROUND}"/>'
    )


def c_panel(center: complex, half: float, size: int, max_iter: int, x0: float = 0.0,
            y0: float = 0.0, rotation: float = 0.0) -> Panel:
    """A window of the parameter plane."""
    from typology import render_fragment

    png = render_fragment((center.real, center.imag), half, size=size, max_iter=max_iter,
                          rotation=rotation, quantize=4)
    return Panel(center, half, size, png, x0, y0, rotation)


def z_panel(c: complex, center: complex, half: float, size: int, max_iter: int, x0: float = 0.0,
            y0: float = 0.0, rotation: float = 0.0, layers=None) -> Panel:
    """A window of the dynamical plane of `z -> z^2 + c`. `layers(Z)` may return a list of
    `(mask, (r, g, b), alpha)` that are painted over the rendering, where `Z` is the array of the
    points of the window (`grid`) and a mask is a boolean array of the same shape."""
    import numpy as np

    from typology import _png_rgb, julia_rgb

    rgb, _ = julia_rgb(c, center, half, size, max_iter, rotation)
    if layers is not None:
        out = rgb.astype(float)
        for mask, color, alpha in layers(grid(center, half, size, rotation)):
            paint = np.asarray(color, dtype=float)
            if paint.ndim == 3:  # a colour for every pixel
                paint = paint[mask]
            out[mask] = out[mask] * (1 - alpha) + paint * alpha
        rgb = np.clip(out, 0, 255).astype(np.uint8)
    return Panel(center, half, size, _png_rgb(rgb, 4), x0, y0, rotation)


def hex_color(value: str) -> tuple[int, int, int]:
    value = value.lstrip("#")
    return tuple(int(value[i : i + 2], 16) for i in (0, 2, 4))  # type: ignore[return-value]


def sub(n: int) -> str:
    """The subscript digits of `n`."""
    return "".join("₀₁₂₃₄₅₆₇₈₉"[int(d)] for d in str(n))


def log_ratio_modulus(r_out: float, r_in: float) -> float:
    """The modulus of the round annulus `r_in < |z| < r_out`."""
    return math.log(r_out / r_in) / (2 * math.pi)
