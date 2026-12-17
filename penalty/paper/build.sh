#!/bin/sh
# Compile a fresh copy with the archived BibTeX bibliography and vector figures.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/penalty-tex.XXXXXXXX")
export SOURCE_DATE_EPOCH=1797447600 FORCE_SOURCE_DATE=1
cp ./*.tex ./main.bbl ./references.bib "$out/"
mkdir "$out/figures"
cp ./figures/*.pdf "$out/figures/"
cd "$out"
for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex > "pass-$pass.log" || {
        tail -30 "pass-$pass.log"
        exit 1
    }
done
if grep -E 'Overfull|Underfull|LaTeX Warning|undefined references|multiply defined|Rerun to get|Missing character|duplicate ignored' main.log; then
    exit 1
fi
printf 'PDF written to %s/main.pdf\n' "$out"
