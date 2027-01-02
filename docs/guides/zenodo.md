# Merge and Zenodo: steps (Palomar deferred)

Order: merge into `main` (done), then deposit the working paper on Zenodo. The Palomar submission is
deferred: it needs a registered Palomar relationship to the repository, which the owner does not
have yet. The Lean project `palomar/` stays in the repository and is checked locally.
Steps marked **(owner)** are decisions or sign-ins that only the owner makes.

## 0. Tools (installed)

`gh` 2.108.0 in `~/.local/bin`, `zenodo_client` (pipx), `jq`, `rsync`, `xelatex`, `pdflatex`.
Zenodo has no official upload CLI; `scripts/zenodo_deposit.py` uses its documented REST API.

- **(owner)** A Zenodo token with scopes `deposit:write` and `deposit:actions`:
  <https://zenodo.org/account/settings/applications/tokens/new/>, then
  save it locally, outside the repository:
  `mkdir -p ~/.config/zenodo && (umask 077; cat > ~/.config/zenodo/token)`, paste, Ctrl-D.
  `ZENODO_TOKEN` in the environment takes precedence over the file.

## 1. Merge

Merges into `main` are squash merges made by hand on the owner's command, following
`scripts/repo_ref.py`; the links of the README, the report and the preprint point to `main`.
Version 180 was merged on 2027-01-01, version 183 on 2027-01-02 (`72a661cd`).

## 2. Zenodo

Published records, all under the concept DOI [10.5281/zenodo.25873871](https://doi.org/10.5281/zenodo.25873871)
(all versions, printed on the title page):

* version 180: record 25873872, [doi:10.5281/zenodo.25873872](https://doi.org/10.5281/zenodo.25873872), published 2027-01-01;
* version 181 (running head equal to the title): record 25874016, [doi:10.5281/zenodo.25874016](https://doi.org/10.5281/zenodo.25874016);
* version 182 (Theorem 4.1 verified in Lean): record 25882618, [doi:10.5281/zenodo.25882618](https://doi.org/10.5281/zenodo.25882618);
* version 183 (two-point proof in Part 1): record 25894743, [doi:10.5281/zenodo.25894743](https://doi.org/10.5281/zenodo.25894743), published 2027-01-02 from `72a661cd`.

Steps for a later version (`newversion` keeps the concept DOI and replaces the files; give it the
latest record):

1. Merge first. On a clean, pushed `main`, rebuild the paper
   (`cd docs/independent && pdflatex main && pdflatex main && pdflatex main`), commit it, check that
   the links of the PDF open, and check offline, without a token:
   ```sh
   python3 scripts/zenodo_deposit.py check
   ```
   It prints the metadata and builds `build/mlc-v<version>-sources.tar.gz` by `git archive HEAD`
   (the TeX sources of the preprint and the Lean projects `palomar/` and `theorem41/`). The version
   is read from the `\date` of `main.tex`.
2. **(owner)** Review the metadata in the script: title, creator (add an ORCID or affiliation
   if wanted), licence CC BY 4.0 (`METADATA["license"]`), description, acknowledgements.
3. Make the draft of the new version:
   ```sh
   python3 scripts/zenodo_deposit.py newversion 25894743   # prints the draft URL, ID and reserved DOI
   python3 scripts/zenodo_deposit.py upload <ID> docs/independent/main.pdf build/mlc-v<version>-sources.tar.gz
   ```
4. **(owner)** Publish (permanent): `python3 scripts/zenodo_deposit.py publish <ID>`.
5. Record the new record here. `README.md` and `palomar/formalization.yaml` use the concept DOI.

## 3. Palomar (deferred)

Kept for later. Palomar requires every `.lean` file of the submitted repository to use the module
system, so `palomar/` goes into its own repository:

```sh
scripts/export_palomar.sh ../mlc-two-point
cd ../mlc-two-point && git add -A && git commit -m "Two-point criterion for Mandelbrot parameter nests"
gh repo create <owner>/mlc-two-point --public --source . --push
gh workflow run palomar-preflight.yml      # submit only after `status: pass`
python3 ../mlc/scripts/palomar_submit.py submit <owner>/mlc-two-point <commit> --relationship <as defined by Palomar>
```

Before that, settle the authorization relationship with Palomar, and check `authors`,
`responsible_maintainers` and the review status in `palomar/formalization.yaml`.
