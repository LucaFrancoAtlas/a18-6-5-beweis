#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == full ]]; then
  root=$PWD
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
  cp ../pair/{group.in,pool21,head.h,solver.h} high.cpp "$d/"
  cd "$d"
  g++ -O3 -march=native -std=c++17 high.cpp -o high
  echo 2 5 9 13 14 | xargs -P "${JOBS:-4}" -n 1 bash -c './high 29 30 1 6 6 "$1" <pool21 >r"$1" 2>log"$1"' job
  cat r{2,5,9,13,14} >rejections.txt
  awk 'NF==9{NF=8;print}' log{2,5,9,13,14} >stats.txt
  cmp "$root/stats.txt" stats.txt
  sha256sum --quiet -c "$root/large.sha256"
  cp rejections.txt "$root/"
  cd "$root"
  python3 -B check.py
fi
