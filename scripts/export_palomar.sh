#!/usr/bin/env bash
# Copy the standalone Palomar project `palomar/` into its own Git repository.
# Usage: scripts/export_palomar.sh TARGET_DIR
# The target becomes the root of the repository that is submitted to Palomar
# (suggested name: kirill-kondrashov/mlc-two-point).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
target=${1:?usage: scripts/export_palomar.sh TARGET_DIR}
mkdir -p "$target"
rsync -a --delete --exclude '/.lake/' --exclude '/.git/' "$root/palomar/" "$target/"
cd "$target"
if [ ! -d .git ]; then
  git init -q -b main
fi
python3 scripts/check_sources.py
echo "Exported to $target. Commit, push to GitHub, then run the workflow 'Palomar mechanical preflight'."
