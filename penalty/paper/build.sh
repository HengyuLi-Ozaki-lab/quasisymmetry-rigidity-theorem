#!/bin/sh
# Run from any directory. Keep all generated files outside the source directory.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/penalty-tex.XXXXXXXX")
export SOURCE_DATE_EPOCH=1797440400 FORCE_SOURCE_DATE=1
cp main.tex "$out/"
cd "$out"
for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex > "pass-$pass.log" || {
        tail -30 "pass-$pass.log"
        exit 1
    }
done
if grep -E 'Overfull|LaTeX Warning|undefined references|Rerun to get' main.log; then
    exit 1
fi
printf 'PDF written to %s/main.pdf\n' "$out"
