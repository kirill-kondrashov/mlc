#!/usr/bin/env python3
"""Check that the figure PDFs that the report includes still hold their raster image.

The figures are SVG files exported by Inkscape. An exporter that does not know an attribute of
the SVG (an older Inkscape drops `href` on `<image>`, the SVG 2 form) leaves the vector labels
and no picture; the report then shows light labels on a white page. The check fails the build
instead. It needs `pdfimages` (poppler) and skips quietly when that is missing.
"""
from __future__ import annotations

import shutil
import subprocess
import sys


def image_count(path: str) -> int:
    out = subprocess.run(["pdfimages", "-list", path], capture_output=True, text=True, check=True)
    return max(0, len(out.stdout.strip().splitlines()) - 2)


def main(paths: list[str]) -> int:
    if shutil.which("pdfimages") is None:
        print("check_figures: pdfimages is not installed, the check is skipped")
        return 0
    bad = [path for path in paths if image_count(path) == 0]
    for path in bad:
        print(f"check_figures: {path} holds no raster image (the export of the SVG dropped it)",
              file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
