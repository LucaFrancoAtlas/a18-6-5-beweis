#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ -z "${PYTHONOPTIMIZE:-}" ]]
top="$PWD"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp *.py *.cpp "$d/"
cd "$d"
python3 -B grids.py > grids.txt
cmp grids.txt "$top/grids.txt"
g++ -O3 -march=native -std=c++17 grid.cpp -o grid
timeout 300 ./grid <grids.txt >finish.txt 2>g.log
cmp g.log "$top/g.log"

g++ -O3 -march=native -std=c++17 canon.cpp -o canon
timeout 300 ./canon <finish.txt
sha256sum --quiet -c "$top/rebuilt.sha256"
for f in reps.txt aut.txt; do cmp "$f" "$top/$f"; done
python3 -B check.py
echo '19 local A OK'
