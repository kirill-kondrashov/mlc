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
            f'href="{self.uri}"/>'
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
    """A text with a dark halo, in the figure's pixels."""
    return (
        f'<text x="{x:.1f}" y="{y:.1f}" fill="{color}" font-size="{size}" '
        f'text-anchor="{anchor}" font-family="{FONT}" {HALO}>{text}</text>'
    )


def svg_open(width: float, height: float, label: str, css: str = "nk-fig",
             xlink: bool = False) -> str:
    extra = ' xmlns:xlink="http://www.w3.org/1999/xlink"' if xlink else ""
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg"{extra} viewBox="0 0 {width:g} {height:g}" '
        f'class="{css}" role="img" aria-label="{label}">'
        f'<rect width="{width:g}" height="{height:g}" fill="#0b1220"/>'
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
