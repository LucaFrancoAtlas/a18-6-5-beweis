#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
engine="${1:-../engine}"
base="${2:-../base}"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B coverage.py "$engine" "$base" >"$d/coverage.txt"
cmp coverage.txt "$d/coverage.txt"
cat "$d/coverage.txt"
g++ -std=c++17 -O3 -march=native "$base/three21/three.cpp" -o "$d/rare"
cat "$base/pair/pool21" "$base/three21/rare.txt" | "$d/rare" 0 5 1 >"$d/rare.txt"
head -n5 "$base/three21/rows.txt" >"$d/reference"
cmp "$d/reference" "$d/rare.txt"
cat "$d/rare.txt"
g++ -std=c++17 -O3 -march=native residual.cpp -o "$d/residual"
"$d/residual" "$engine" "$base" >"$d/residual.txt"
cmp residual.txt "$d/residual.txt"
cat "$d/residual.txt"
if [[ "${3:-}" == join ]]; then
    g++ -std=c++17 -O3 -march=native rejoin.cpp -o "$d/rejoin"
    "$d/rejoin" "$engine" >"$d/rejoin.txt"
    cmp rejoin.txt "$d/rejoin.txt"
    cat "$d/rejoin.txt"
fi
echo 'Audit of degree-30 branch passed.'
