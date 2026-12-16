#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p tmp/pdfs logs
export max_print_line=240
typeset_paper(){
 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=tmp/pdfs main.tex >"logs/$1.log" || { tail -30 "logs/$1.log"; exit 1; }
}
typeset_paper pass1
(cd tmp/pdfs && BIBINPUTS=../..: bibtex main) >logs/bibtex.log
typeset_paper pass2
typeset_paper pass3
typeset_paper typeset
cp tmp/pdfs/main.pdf main.pdf
pdfinfo main.pdf >logs/pdfinfo.txt
pdftotext -layout main.pdf tmp/pdfs/main.txt
grep -E 'Warning|Overfull|Underfull|Missing character|Output written' logs/typeset.log
if grep -Eq 'Overfull|Missing character|undefined|multiply defined|LaTeX (Font )?Warning|Package hyperref Warning' logs/typeset.log; then exit 1; fi
if grep -Eq 'Warning--|error message' logs/bibtex.log; then exit 1; fi
