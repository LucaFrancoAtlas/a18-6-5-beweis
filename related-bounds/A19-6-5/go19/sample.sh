#!/usr/bin/env bash
# Run both enumerators on one type with a triangle and one without.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
[[ -z "${PYTHONOPTIMIZE:-}" ]]
top=$PWD
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp -r ../a19 "$d/"
mkdir "$d/go19"
cp *.py *.cpp *.tsv "$d/go19/"
cd "$d/go19"
python3 -B root.py
cmp data.in "$top/data.in"
python3 -B ex.py
cmp recover.cpp "$top/recover.cpp"
for variant in main recover; do
    g++ -O3 -march=native -std=c++17 "$variant.cpp" -o "$variant"
    "./$variant" 213 275 61 <data.in >sample.out 2>"$variant.log"
    if [[ "$variant" == main ]]; then table=short.tsv; else table=long.tsv; fi
    awk '$1==213 || $1==274' "$table" | cmp sample.out -
done
awk '$1=="triangle" {$1=""; sub(/^ /,"");print}' recover.log > sample.tri
awk '$1==213 || $1==274' triangles.tsv | cmp sample.tri -
echo 'Two root types regenerated (213 and 274).'
python3 -B check.py
cmp certificates.json "$top/certificates.json"
cmp summary.json "$top/summary.json"
python3 -B controls.py
echo 'Sample and stored final cases OK.'
