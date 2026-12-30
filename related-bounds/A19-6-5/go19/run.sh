#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ -z "${PYTHONOPTIMIZE:-}" ]]
top="$PWD"; d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp -r ../a19 "$d/"
mkdir "$d/go19"
cp *.py *.cpp "$d/go19"
cd "$d/go19"
python3 -B root.py
cmp data.in "$top/data.in"
python3 -B ex.py
cmp recover.cpp "$top/recover.cpp"
jobs=${JOBS:-4}
[[ "$jobs" =~ ^[1-9][0-9]?$ ]]
for variant in main recover; do
    g++ -O3 -march=native -std=c++17 "$variant.cpp" -o "$variant"
    pids=()
    for ((k=0;k<jobs;k++));do
       timeout 7200 "./$variant" "$k" 275 "$jobs" <data.in >"$variant.run.$k" 2>"$variant.log.$k" &
       pids+=("$!")
    done
    rc=0; for p in "${pids[@]}";do wait "$p" || rc=1;done
    [[ "$rc" == 0 ]]
    if [[ "$variant" == main ]];then table=short.tsv;else table=long.tsv; fi
    LC_ALL=C sort -k1,1n -k2,2n "$variant".run.* >"$table"
    cmp "$table" "$top/$table"
done
awk '$1=="triangle" {$1=""; sub(/^ /,"");print}' recover.log.* | LC_ALL=C sort -k1,1n -k2,2n -k3,3n -k4,4n >triangles.tsv
cmp triangles.tsv "$top/triangles.tsv"
python3 -B check.py
cmp certificates.json "$top/certificates.json"
python3 -B controls.py
echo '19 global replay OK'
