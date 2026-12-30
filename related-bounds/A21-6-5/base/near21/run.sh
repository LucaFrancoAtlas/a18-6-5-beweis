#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp audit.py canon.cpp cross_base.py grids_check.py grids.txt miss.cpp fast.cpp "$work/"
cp all/aut.txt all/reps.txt "$work/"
cd "$work"
mkdir all
g++ -std=c++17 -O3 -march=native miss.cpp -o miss
g++ -std=c++17 -O3 -march=native fast.cpp -o fast
g++ -std=c++17 -O3 -march=native canon.cpp -o canon
python3 -B grids_check.py grids.txt
./miss > rawM
./fast < grids.txt > rawF
(cd all && cat ../rawM ../rawF | ../canon)
cmp reps.txt all/reps.txt
cmp aut.txt all/aut.txt
python3 -B audit.py
echo 'OK'
