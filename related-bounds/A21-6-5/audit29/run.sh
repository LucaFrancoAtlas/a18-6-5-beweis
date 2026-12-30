#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
B=$(realpath "${BASE:-../base}")
R=$(realpath "${RESIDUAL:-../residual}")
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
g++ -std=c++17 -O3 -march=native mass.cpp -o "$W/mass"
python3 -B coverage.py "$R" | cmp coverage.txt -
case "${1:-quick}" in
  quick)
    "$W/mass" "$B" "$R/make.txt" | cmp mass.txt -
    ;;
  full)
    "$W/mass" "$B" "$R/make.txt" "$R/db" | cmp mass.txt -
    g++ -std=c++17 -O3 -march=native routecheck.cpp -o "$W/routecheck"
    "$W/routecheck" "$B" "$R" | cmp routecheck.txt -
    g++ -std=c++17 -O3 -march=native corecheck.cpp -o "$W/corecheck"
    "$W/corecheck" "$R/cores.bin" | cmp corecheck.txt -
    ;;
  *) exit 1;;
esac
echo OK
