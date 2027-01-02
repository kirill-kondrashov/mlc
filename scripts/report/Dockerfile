# The tools of `make report-pdf` (xelatex with the fonts of docs/report/progress.tex, inkscape) for a
# machine that has neither of them and no root: see scripts/report/build_pdf.sh.
FROM ubuntu:24.04
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      texlive-xetex texlive-latex-recommended texlive-latex-extra \
      texlive-fonts-recommended texlive-lang-english \
      fonts-noto-core fonts-dejavu-core inkscape ca-certificates \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /work
