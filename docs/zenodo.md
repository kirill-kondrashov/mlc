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

## 1. Merge (done)

Version 180 was merged into `main` by a squash merge on 2027-01-01, following
`scripts/repo_ref.py`; the links of the README, the report and the proof graph point to `main`.

## 2. Zenodo

Version 181 (running head equal to the title): record 25874016, [doi:10.5281/zenodo.25874016](https://doi.org/10.5281/zenodo.25874016).
Version 182 (Theorem 4.1 verified in Lean, project `theorem41`): record 25882618, [doi:10.5281/zenodo.25882618](https://doi.org/10.5281/zenodo.25882618).
Version 180: record 25873872, [doi:10.5281/zenodo.25873872](https://doi.org/10.5281/zenodo.25873872), published 2027-01-01; concept DOI (all versions) [10.5281/zenodo.25873871](https://doi.org/10.5281/zenodo.25873871).
The steps below are for later versions (`newversion <ID>` makes the draft of a new version, which keeps the concept DOI).

1. On a clean `main`, rebuild the paper (`cd docs/independent && pdflatex main && pdflatex main`)
   and check offline, without a token:
   ```sh
   python3 scripts/zenodo_deposit.py check
   ```
   It prints the metadata and builds `build/mlc-v<version>-sources.tar.gz` by `git archive HEAD`
   (the TeX sources of the preprint and the Lean project `palomar/`). The version is read from
   the `\date` of `main.tex`.
2. **(owner)** Review the metadata in the script: title, creator (add an ORCID or affiliation
   if wanted), licence CC BY 4.0 (`METADATA["license"]`), description, acknowledgements.
3. Draft with a reserved DOI (optionally first on the sandbox, with a sandbox token and
   `--sandbox`):
   ```sh
   python3 scripts/zenodo_deposit.py draft      # prints the draft URL, the ID and the reserved DOI
   ```
4. Optionally put the DOI on the title page, rebuild, commit, and replace the file:
   `python3 scripts/zenodo_deposit.py upload <ID> docs/independent/main.pdf`.
5. **(owner)** Publish (permanent): `python3 scripts/zenodo_deposit.py publish <ID>`.
6. Add the DOI to `README.md` and to the `id` of the source in `palomar/formalization.yaml`.
   Later versions: "New version" of the same record keeps the concept DOI.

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
