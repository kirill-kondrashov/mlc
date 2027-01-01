# Merge and Zenodo: steps (Palomar deferred)

Order: merge into `main`, then deposit the working paper on Zenodo. The Palomar submission is
deferred: it needs a registered Palomar relationship to the repository, which the owner does not
have yet. The Lean project `palomar/` stays in the repository and is checked locally.
Steps marked **(owner)** are decisions or sign-ins that only the owner makes.

## 0. Tools (installed)

`gh` 2.108.0 in `~/.local/bin`, `zenodo_client` (pipx), `jq`, `rsync`, `xelatex`, `pdflatex`.
Zenodo has no official upload CLI; `scripts/zenodo_deposit.py` uses its documented REST API.

- **(owner)** `gh auth login` once, for the pull request (the device code is entered in the
  browser).
- **(owner)** A Zenodo token with scopes `deposit:write` and `deposit:actions`:
  <https://zenodo.org/account/settings/applications/tokens/new/>, then
  `export ZENODO_TOKEN=...` (keep it out of the repository and out of the shell history).

## 1. Merge `necklace_unification` into `main`

1. Check on the branch:
   ```sh
   make build && make check
   python3 scripts/test_independent.py
   cd palomar && ./scripts/verify_comparator.sh && cd ..
   ```
2. Commit the branch and push it; open a pull request to `main` and wait for the CI.
3. **(owner)** Merge. The repository uses a squash merge by hand (see `scripts/repo_ref.py`):
   ```sh
   git switch main && git pull
   git merge --squash necklace_unification
   make report-pdf                      # the report links now point to main
   git add docs/mlc_progress_ref.tex docs/mlc_progress.pdf
   git commit                           # the hook checks the reference and the milestone
   git push
   ```
4. Links in `README.md` and in the preprint that name the branch `necklace_unification`
   (proof graph, report, the library in Appendix A) should be switched to `main` in the same
   commit.

## 2. Zenodo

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
