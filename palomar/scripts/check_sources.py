#!/usr/bin/env python3
"""Check that every Lean source starts with `module` and has at most 10,000 lines."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HEADER = re.compile(r"\A(?:\s|--[^\n]*\n|/-(?!-|!).*?-/)*module\b", re.S)


def main() -> int:
    failed = False
    for path in sorted(ROOT.rglob("*.lean")):
        if ".lake" in path.parts or ".git" in path.parts:
            continue
        rel = path.relative_to(ROOT)
        if path.is_symlink():
            print(f"{rel}: symbolic link")
            failed = True
            continue
        text = path.read_text(encoding="utf-8")
        if path.name != "lakefile.lean" and not HEADER.match(text):
            print(f"{rel}: missing `module` header")
            failed = True
        if text.count("\n") + (not text.endswith("\n")) > 10_000:
            print(f"{rel}: more than 10,000 lines")
            failed = True
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    for line in challenge.splitlines():
        if re.match(r"\s*(public\s+)?import\s", line) and "Mathlib" not in line:
            print(f"Challenge.lean imports outside Mathlib: {line}")
            failed = True
    if not failed:
        print("Lean sources: ok")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
