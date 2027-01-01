#!/usr/bin/env python3
"""Submit the Palomar project through the documented `gh` path, without the browser.

Protocol: https://submit.palomar-registry.org/llms.txt. Needs an authenticated `gh`
(`gh auth login`, with the `gist` scope) that can push to the submitted repository.

    python3 scripts/palomar_submit.py submit OWNER/REPO COMMIT   # steps 1-5, saves the token
    python3 scripts/palomar_submit.py status                     # GET /api/submission
    python3 scripts/palomar_submit.py review                     # GET /api/review (private)
    python3 scripts/palomar_submit.py register REVIEW_SHA256     # permanent and public
    python3 scripts/palomar_submit.py withdraw

`submit` asks for confirmation of the repository, commit, Comparator path and relationship,
which are recorded permanently. The access token is stored in ~/.config/palomar/token.json
(mode 600); treat it as a credential. `register` publishes the repository, commit and review.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path

HOST = "https://submit.palomar-registry.org"
STATE = Path.home() / ".config" / "palomar" / "token.json"
COMPARATOR = "comparator.json"


def http(method: str, path: str, data=None, token: str | None = None) -> dict:
    headers = {"Content-Type": "application/json", "Accept": "application/json"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    body = json.dumps(data).encode() if data is not None else None
    req = urllib.request.Request(HOST + path, data=body, method=method, headers=headers)
    try:
        with urllib.request.urlopen(req) as resp:
            text = resp.read().decode()
    except urllib.error.HTTPError as err:
        text = err.read().decode()
        sys.exit(f"{method} {path}: {err.code} {text[:2000]}")
    try:
        return json.loads(text)
    except json.JSONDecodeError:
        sys.exit(f"{method} {path}: unexpected answer {text[:500]}")


def gh(*args: str, stdin: str | None = None) -> str:
    out = subprocess.run(["gh", *args], input=stdin, capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(f"gh {' '.join(args)}: {out.stderr.strip()}")
    return out.stdout


def token() -> str:
    if not STATE.exists():
        sys.exit(f"no token in {STATE}; run `submit` first")
    return json.loads(STATE.read_text())["access_token"]


def submit(repo: str, commit: str, existing: str | None, relationship: str) -> None:
    if len(commit) != 40:
        sys.exit("COMMIT must be the full 40-character SHA")
    print(f"repository:            {repo}\ncommit:                {commit}\n"
          f"comparator config:     {COMPARATOR}\nrelationship (public): {relationship}")
    if existing:
        print(f"new version of:        {existing}")
    if input("Submit with these values? Type yes: ").strip() != "yes":
        sys.exit("cancelled")
    body = {"repository": repo, "commit": commit, "comparator_config_path": COMPARATOR,
            "authorization_relationship": relationship}
    if existing:
        body["existing_id"] = existing
    intake = http("POST", "/api/submit", body)
    challenge, secret = intake["challenge"], intake["pending_secret"]
    tag = f"refs/tags/palomar-verify-{challenge}"
    gist_id = None
    try:
        gh("api", "-X", "POST", f"repos/{repo}/git/refs", "-f", f"ref={tag}", "-f", f"sha={commit}")
        gist = json.loads(gh("api", "-X", "POST", "gists", "--input", "-", stdin=json.dumps(
            {"public": False, "files": {"palomar.txt": {"content": challenge}}})))
        gist_id = gist["id"]
        result = http("POST", "/api/verify", {"pending_secret": secret, "gist_id": gist_id})
    finally:
        for args in ([f"repos/{repo}/git/{tag}"],
                     [f"gists/{gist_id}"] if gist_id else []):
            if args:
                try:
                    gh("api", "-X", "DELETE", *args)
                except RuntimeError as err:
                    print(f"warning: {err}", file=sys.stderr)
    STATE.parent.mkdir(parents=True, exist_ok=True)
    STATE.touch(mode=0o600)
    STATE.write_text(json.dumps(result, indent=2))
    print(f"submission {result.get('submission_id')}; token saved to {STATE}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("submit")
    s.add_argument("repo")
    s.add_argument("commit")
    s.add_argument("--existing-id", help="PALOMAR-YYYY-MM-DD-NNNNNN, for a new version")
    s.add_argument("--relationship", required=True,
                   help="authorization relationship to the repository, as defined by Palomar")
    sub.add_parser("status")
    sub.add_parser("review")
    r = sub.add_parser("register")
    r.add_argument("review_sha256")
    sub.add_parser("withdraw")
    args = ap.parse_args()
    if args.cmd == "submit":
        submit(args.repo, args.commit, args.existing_id, args.relationship)
    elif args.cmd == "status":
        print(json.dumps(http("GET", "/api/submission", token=token()), indent=2))
    elif args.cmd == "review":
        print(json.dumps(http("GET", "/api/review", token=token()), indent=2))
    elif args.cmd == "register":
        if input("Registration makes the repository, commit and review public. Type register: ") != "register":
            sys.exit("cancelled")
        print(json.dumps(http("POST", "/register", {"review_sha256": args.review_sha256},
                              token=token()), indent=2))
    elif args.cmd == "withdraw":
        print(json.dumps(http("POST", "/withdraw", {}, token=token()), indent=2))


if __name__ == "__main__":
    main()
