#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp -- *.cpp *.py grids.txt pool21 "$work/"
cd "$work"
python3 -B gridcheck.py
python3 -B sym.py
python3 -B symS.py
for src in runM runS canon audit triples low; do
    g++ -std=c++17 -O3 -march=native "$src.cpp" -o "$src"
done
printf '%s\n' S5 S4 M2 M3 M4 M5 M6 M1 M0 S3 S2 S1 S0 |
    xargs -P "${JOBS:-2}" -n 1 bash -c '
      if [[ $1 = M* ]]; then
        ./runM "${1#M}" >"$1"
      else
        ./runS 1 0 0 "${1#S}" <grids.txt >"$1"
      fi' go
mkdir M S only3
(cd M; cat ../M{0..6} | ../canon; cat ../M{0..6} | ../audit >distribution.txt)
(cd S; cat ../S{0..5} | ../canon; cat ../S{0..5} | ../audit S >distribution.txt)
cat M/reps.txt S/reps.txt >reps.txt
cat M/distribution.txt S/distribution.txt >distribution.txt
cp M/aut.txt aut.txt
awk -v n="$(wc -l <M/reps.txt)" '{$1+=n;print}' S/aut.txt >>aut.txt
./low <reps.txt >low.txt
(cd only3; ../canon <../low.txt; cmp ../low.txt reps.txt)
./triples <pool21 >tri.txt
python3 -B profiles.py >profiles.txt
for f in distribution.txt tri.txt profiles.txt only3/reps.txt only3/aut.txt;do
    cmp "$base/$f" "$f"
done
sha256sum --quiet -c "$base/large.sha256"
cp reps.txt aut.txt "$base/"
echo OK
