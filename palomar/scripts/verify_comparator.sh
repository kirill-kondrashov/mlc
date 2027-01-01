#!/usr/bin/env bash
# Check Solution against Challenge with `lake comparator` and the kernels bundled in the
# toolchain (Lean, NanoDa, con-ron), as Palomar does. Needs bubblewrap (`bwrap`).
set -euo pipefail
cd "$(dirname "$0")/.."
prefix=$(lean --print-prefix)
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX.json")
trap 'rm -f "$config"' EXIT
python3 - "$prefix" "$config" <<'PY'
import json, sys
prefix, out = sys.argv[1:]
c = json.load(open("comparator.json", encoding="utf-8"))
c.pop("enable_nanoda", None)
c["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"], "con-ron": [f"{prefix}/bin/con-ron"]}
json.dump(c, open(out, "w", encoding="utf-8"), indent=2)
PY
lake exe cache get
lake build
lake comparator --config "$config"
