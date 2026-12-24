#!/bin/sh
# Build the paper: run every check (../verify_all.py), then Markdown -> LaTeX -> PDF.
set -e
cd "$(dirname "$0")"
(cd .. && python3 -I verify_all.py > outputs/verify_all.log)
pandoc longest-plan-paper.md -s -o longest-plan-paper.tex
tectonic -X compile longest-plan-paper.tex
