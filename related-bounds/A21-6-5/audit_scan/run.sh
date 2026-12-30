#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -march=native -std=c++17 -fopenmp "$src/match.cpp" -o "$tmp/match"
if [[ $# == 0 ]]; then set -- verify "$src/../residual"; fi
OMP_NUM_THREADS="${OMP_NUM_THREADS:-3}" "$tmp/match" "$@" >"$tmp/results"
cat "$tmp/results"
cmp "$src/report.txt" "$tmp/results"
printf '%s\n' 'AUDIT SCAN OK'
