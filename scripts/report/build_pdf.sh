#!/bin/bash
# docs/mlc_progress.pdf without `make`, xelatex or inkscape on the host: the steps of
# `make report-pdf` run in a Docker image (about 1.4 GB, built once). The host needs only
# `lake`, numpy and Docker; no root. Run from anywhere:  scripts/report/build_pdf.sh
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"
image=mlc-report:latest
docker image inspect "$image" > /dev/null 2>&1 || docker build -t "$image" scripts/report
python3 scripts/generate_dependency_graph_site.py --output site
docker run --rm -u "$(id -u):$(id -g)" -e HOME=/tmp -v "$root:/work" "$image" bash -ec '
  mkdir -p docs
  for n in commits routes types necklace_claims necklace_towers problems subsets; do
    cp site/mlc_conjecture/progress_$n.tex docs/mlc_progress_$n.tex
  done
  inkscape site/mlc_conjecture/progress_map.svg --export-filename=docs/mlc_progress_map.pdf
  inkscape site/mlc_conjecture/progress_necklace_global.svg --export-filename=docs/mlc_necklace_global.pdf
  inkscape site/mlc_conjecture/progress_necklace_zoom.svg --export-filename=docs/mlc_necklace_zoom.pdf
  for i in 1 2 3; do
    xelatex -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=docs docs/mlc_progress.tex > /dev/null
  done'
ls -l docs/mlc_progress.pdf
