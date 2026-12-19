"""Lean names and file paths for the tables of the report: escaped, with places where a line may break
(after a dot, a slash, an underscore and between the words of a camel-case name)."""
from __future__ import annotations

import re

_SPECIAL = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "#": r"\#", "$": r"\$", "{": r"\{",
            "}": r"\}", "~": r"\~{}", "^": r"\^{}", "_": r"\_"}
_BREAK = r"\allowbreak{}"


def tex_name(name: str) -> str:
    """`name` as TeX text for `\\texttt`: `A.bC_d/e` becomes `A.\\allowbreak{}b\\allowbreak{}C\\_\\allowbreak{}d/\\allowbreak{}e`."""
    out = []
    previous = ""
    for char in name:
        if char.isupper() and previous.islower():
            out.append(_BREAK)
        out.append(_SPECIAL.get(char, char))
        if char in "._/-":
            out.append(_BREAK)
        previous = char
    return "".join(out)
