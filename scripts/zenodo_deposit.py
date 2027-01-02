#!/usr/bin/env python3
"""Deposit the working paper on Zenodo through its REST API, with as little web UI as possible.

The only step in the browser: create a personal access token at
https://zenodo.org/account/settings/applications/tokens/new/ with the scopes
`deposit:write` and `deposit:actions`, and save it in ~/.config/zenodo/token (mode 600), or
export it as ZENODO_TOKEN. A sandbox token goes to ~/.config/zenodo/sandbox_token.

    python3 scripts/zenodo_deposit.py check              # offline: metadata and files (no token)
    python3 scripts/zenodo_deposit.py draft              # draft + upload + metadata + reserved DOI
    python3 scripts/zenodo_deposit.py --sandbox draft    # the same on sandbox.zenodo.org (test)
    python3 scripts/zenodo_deposit.py newversion ID      # draft of a new version of a published record
    python3 scripts/zenodo_deposit.py upload ID FILE...  # replace or add files of a draft
    python3 scripts/zenodo_deposit.py publish ID         # publish: permanent, cannot be undone

`draft` uploads the paper and a source archive built by `git archive HEAD` (the TeX sources
of the preprint and the Lean projects `palomar/` and `theorem41/`), so run it on a clean `main`.
A draft can be inspected and edited on the Zenodo page before `publish`.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "docs" / "independent" / "main.pdf"
MAIN_TEX = ROOT / "docs" / "independent" / "main.tex"
SOURCES = ("docs/independent", "palomar", "theorem41")
REPO = "https://github.com/kirill-kondrashov/mlc"


def paper_version() -> str:
    m = re.search(r"\\date\{Working paper, version (\d+),", MAIN_TEX.read_text())
    if not m:
        sys.exit(f"no version in the \\date of {MAIN_TEX}")
    return m.group(1)


VERSION = paper_version()

METADATA = {
    "title": "Local connectivity of the Mandelbrot set by comparing two parameters, "
             "and prospective routes",
    "upload_type": "publication",
    "publication_type": "workingpaper",
    "creators": [{"name": "Kondrashov, Kirill"}],
    "version": VERSION,
    "language": "eng",
    "access_right": "open",
    "license": "cc-by-4.0",
    "prereserve_doi": True,
    "keywords": ["Mandelbrot set", "local connectivity", "MLC", "holomorphic dynamics", "Lean 4"],
    "description": (
        f"<p>Working paper, version {VERSION}. Part 1 proves local connectivity of the Mandelbrot "
        "set (MLC) through a two-point criterion: at infinitely many levels of a nest, one pair "
        "with a boundary point spans a fixed fraction of the diameter at bounded hyperbolic "
        "distance in an explicit domain, and Harnack's inequality gives shrinking. Manvir Jaswal "
        "announced a proof of MLC and Kaarel Kurik published a Lean proof that follows it; the "
        "argument here uses two of Jaswal's comparisons and replaces his size estimates.</p>"
        "<p>The result (Theorem 4.1) is verified in Lean 4 with the axioms propext, "
        "Classical.choice and Quot.sound. The two-point argument is formalized on Mathlib and Tau "
        "Ceti (projects palomar and theorem41); the cited inputs are taken from their Lean proofs "
        "in Kurik's library mandelbrot-mlc. The Lean sources are in the repository and in the "
        "source archive of this record.</p>"
        "<p>Part 2 keeps other routes and developments for later notes; the proof does not use "
        "it. The paper has not been independently reviewed.</p>"
    ),
    "related_identifiers": [
        {"identifier": REPO, "relation": "isSupplementedBy", "resource_type": "software"},
        {"identifier": f"{REPO}/tree/main/palomar", "relation": "isSupplementedBy",
         "resource_type": "software"},
        {"identifier": f"{REPO}/tree/main/theorem41", "relation": "isSupplementedBy",
         "resource_type": "software"},
        {"identifier": "https://github.com/KaarelKurik/mandelbrot-mlc", "relation": "references",
         "resource_type": "software"},
        {"identifier": "10.5281/zenodo.25542974", "relation": "references"},
        {"identifier": "10.5281/zenodo.25506930", "relation": "references"},
        {"identifier": "10.5281/zenodo.25506943", "relation": "references"},
    ],
    "notes": (
        "Acknowledgments. We thank Sergey (sergantche) for the Lean proof of the area formula "
        "with bounded multiplicity for holomorphic maps (pull request 99) and Ilya (ilerik) for "
        "his active participation in the discussions. We thank Dmitry Redkin for drawing our "
        "attention to satellite copies with unbounded periods (issue 101) and for reviewing part "
        "of the repository (pull request 102). The reply of an expert to our question on an "
        "earlier draft helped us isolate the multiplier estimates needed in Section 3.1 and "
        "explain why controlling only the component through the attachment may fall short "
        "(Proposition I.6). The author thanks his wife, Hanna Kondrashova (hannakond), for her "
        "love, comments and support, and for the link to J. Shallit's talk, whose prompts were "
        "used to check the manuscript."
    ),
}


TOKEN_DIR = Path.home() / ".config" / "zenodo"


def read_token(base: str) -> str:
    path = TOKEN_DIR / ("sandbox_token" if "sandbox" in base else "token")
    if not path.is_file():
        sys.exit(f"no token: set ZENODO_TOKEN or write it to {path} (chmod 600)")
    if path.stat().st_mode & 0o077:
        sys.exit(f"{path} is readable by others: chmod 600 {path}")
    return path.read_text().strip()


def api(base: str, method: str, path: str, data=None, raw: bytes | None = None):
    token = os.environ.get("ZENODO_TOKEN") or read_token(base)
    url = path if path.startswith("http") else f"{base}/api{path}"
    headers = {"Authorization": f"Bearer {token}"}
    body = raw
    if data is not None:
        body = json.dumps(data).encode()
        headers["Content-Type"] = "application/json"
    elif raw is not None:
        headers["Content-Type"] = "application/octet-stream"
    req = urllib.request.Request(url, data=body, method=method, headers=headers)
    try:
        with urllib.request.urlopen(req) as resp:
            text = resp.read().decode()
    except urllib.error.HTTPError as err:
        sys.exit(f"{method} {url}: {err.code} {err.read().decode()}")
    return json.loads(text) if text else {}


def upload(base: str, dep: dict, files: list[Path]) -> None:
    bucket = dep["links"]["bucket"]
    for f in files:
        api(base, "PUT", f"{bucket}/{f.name}", raw=f.read_bytes())
        print(f"uploaded {f.name}")


def source_archive(ref: str) -> Path:
    dirty = subprocess.run(["git", "-C", str(ROOT), "status", "--porcelain", "--", *SOURCES],
                           capture_output=True, text=True, check=True).stdout
    if dirty:
        print(f"warning: uncommitted changes in {', '.join(SOURCES)}; the archive uses --ref",
              file=sys.stderr)
    out = ROOT / "build" / f"mlc-v{VERSION}-sources.tar.gz"
    out.parent.mkdir(exist_ok=True)
    res = subprocess.run(["git", "-C", str(ROOT), "archive", "--format=tar.gz",
                          f"--prefix=mlc-v{VERSION}/", "-o", str(out), ref, "--", *SOURCES],
                         capture_output=True, text=True)
    if res.returncode:
        sys.exit(f"git archive {ref} failed (are {', '.join(SOURCES)} committed?): {res.stderr}")
    return out


def check(files: list[Path]) -> None:
    print(json.dumps(METADATA, indent=2, ensure_ascii=False))
    for f in files:
        if not f.is_file():
            sys.exit(f"missing file: {f}")
        print(f"file {f.name}: {f.stat().st_size} bytes")
    if PAPER.stat().st_mtime < MAIN_TEX.stat().st_mtime:
        sys.exit(f"{PAPER.name} is older than {MAIN_TEX.name}: rebuild the paper")
    print("ok")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--sandbox", action="store_true", help="use sandbox.zenodo.org")
    ap.add_argument("--ref", default="HEAD", help="commit or tree of the source archive")
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("check", "draft"):
        d = sub.add_parser(name)
        d.add_argument("files", nargs="*", type=Path,
                       help="default: the paper and the source archive")
    n = sub.add_parser("newversion")
    n.add_argument("id", help="any published version of the record")
    u = sub.add_parser("upload")
    u.add_argument("id")
    u.add_argument("files", nargs="+", type=Path)
    p = sub.add_parser("publish")
    p.add_argument("id")
    args = ap.parse_args()
    base = "https://sandbox.zenodo.org" if args.sandbox else "https://zenodo.org"

    if args.cmd in ("check", "draft") and not args.files:
        args.files = [PAPER, source_archive(args.ref)]
    if args.cmd == "check":
        check(args.files)
    elif args.cmd == "draft":
        check(args.files)
        dep = api(base, "POST", "/deposit/depositions", data={})
        upload(base, dep, args.files)
        dep = api(base, "PUT", f"/deposit/depositions/{dep['id']}", data={"metadata": METADATA})
        doi = dep["metadata"].get("prereserve_doi", {}).get("doi")
        print(f"draft {dep['id']}: {dep['links']['html']}")
        print(f"reserved DOI: {doi}")
    elif args.cmd == "newversion":
        old = api(base, "POST", f"/deposit/depositions/{args.id}/actions/newversion")
        dep = api(base, "GET", old["links"]["latest_draft"])
        for f in dep.get("files", []):
            api(base, "DELETE", f"/deposit/depositions/{dep['id']}/files/{f['id']}")
        dep = api(base, "PUT", f"/deposit/depositions/{dep['id']}", data={"metadata": METADATA})
        doi = dep["metadata"].get("prereserve_doi", {}).get("doi")
        print(f"draft {dep['id']} (version {VERSION}): {dep['links']['html']}")
        print(f"reserved DOI: {doi}; put it on the title page, commit, then `upload` and `publish`")
    elif args.cmd == "upload":
        dep = api(base, "GET", f"/deposit/depositions/{args.id}")
        upload(base, dep, args.files)
    elif args.cmd == "publish":
        dep = api(base, "POST", f"/deposit/depositions/{args.id}/actions/publish")
        print(f"published: https://doi.org/{dep['doi']}")


if __name__ == "__main__":
    main()
