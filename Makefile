.PHONY: slices all build check check-progress test-scripts install-hooks cache clean graphs serve report-pdf seed

all: check

cache:
	lake exe cache get

build:
	lake build

check: build
	lake env lean --run check_axioms.lean

check-progress:
	python3 scripts/check_progress.py

test-scripts:
	python3 scripts/test_map_raster.py
	python3 scripts/test_progress_ledger.py
	python3 scripts/test_typology.py
	python3 scripts/test_necklace.py
	python3 scripts/test_gallery.py
	python3 scripts/test_subsets.py
	python3 scripts/test_problems.py
	python3 scripts/test_repo_ref.py
	python3 scripts/test_necklace_graph.py
	python3 scripts/test_bibliography.py
	python3 scripts/test_programme_questions.py

install-hooks:
	git config core.hooksPath .githooks

graphs: build
	python3 scripts/generate_dependency_graph_site.py --output site

serve: graphs
	python3 scripts/serve_graph_site.py --directory site --port 8000

# The tower of the 1/3 bulb, slice by slice (appendix of the report): ten slices, about half an hour on eight cores,
# cached in docs/slices; the centers and the limit come from docs/necklace/tower_hp.json (scripts/necklace_deep.py).
slices:
	python3 scripts/necklace_slices.py --out docs/slices
	for f in docs/slices/slice_*.svg docs/slices/stack3d.svg; do inkscape $$f --export-filename=$${f%.svg}.pdf; done
	python3 scripts/check_figures.py docs/slices/slice_*.pdf docs/slices/stack3d.pdf

report-pdf: graphs
	mkdir -p docs
	cp site/mlc_conjecture/progress_commits.tex docs/mlc_progress_commits.tex
	cp site/mlc_conjecture/progress_routes.tex docs/mlc_progress_routes.tex
	cp site/mlc_conjecture/progress_types.tex docs/mlc_progress_types.tex
	cp site/mlc_conjecture/progress_necklace_claims.tex docs/mlc_progress_necklace_claims.tex
	cp site/mlc_conjecture/progress_necklace_towers.tex docs/mlc_progress_necklace_towers.tex
	cp site/mlc_conjecture/progress_problems.tex docs/mlc_progress_problems.tex
	cp site/mlc_conjecture/progress_subsets.tex docs/mlc_progress_subsets.tex
	inkscape site/mlc_conjecture/progress_map.svg --export-filename=docs/mlc_progress_map.pdf
	inkscape site/mlc_conjecture/progress_necklace_global.svg --export-filename=docs/mlc_necklace_global.pdf
	inkscape site/mlc_conjecture/progress_necklace_zoom.svg --export-filename=docs/mlc_necklace_zoom.pdf
	python3 scripts/check_figures.py docs/mlc_progress_map.pdf docs/mlc_necklace_global.pdf docs/mlc_necklace_zoom.pdf
	python3 scripts/repo_ref.py $(if $(REPO_REF),--ref $(REPO_REF))
	python3 scripts/programme_questions.py --diagram docs/mlc_progress_programme_diagram.tex --table docs/mlc_progress_questions.tex
	python3 scripts/bibliography.py --tex docs/mlc_progress_bibliography.tex --counts-tex docs/mlc_progress_bibliography_counts.tex
	python3 scripts/literature_scan.py --no-fetch --tex docs/mlc_progress_literature.tex
	xelatex -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=docs docs/mlc_progress.tex
	xelatex -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=docs docs/mlc_progress.tex
	xelatex -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=docs docs/mlc_progress.tex

.cache_marker: lake-manifest.json lean-toolchain
	lake exe cache get
	touch .cache_marker

# Publish the local build outputs of the grid tiles as the seed of CI (docs/ci.md).
seed: build
	python3 scripts/ci_grid.py pack --with-defs --level 10 --out .ci/tiles-all.tar.zst
	python3 scripts/ci_grid.py seed-push --archive .ci/tiles-all.tar.zst

clean:
	rm -f .cache_marker
	rm -rf .ci
	rm -f docs/mlc_progress.aux docs/mlc_progress.log docs/mlc_progress.out docs/mlc_progress.toc
	rm -f docs/mlc_progress_map.pdf docs/mlc_necklace_global.pdf docs/mlc_necklace_zoom.pdf
	rm -f docs/mlc_progress_commits.tex docs/mlc_progress_routes.tex docs/mlc_progress_types.tex docs/mlc_progress_problems.tex docs/mlc_progress_subsets.tex
	rm -f docs/mlc_progress_necklace_claims.tex docs/mlc_progress_necklace_towers.tex
