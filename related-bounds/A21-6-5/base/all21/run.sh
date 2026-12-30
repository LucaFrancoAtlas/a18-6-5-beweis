#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
cp ../pair/pool21 .
    g++ -O3 -march=native -std=c++17 extended.cpp -o extended
    n=${JOBS:-4}; pids=()
    for ((i=0;i<n;++i));do ./extended "$i" 71 "$n" 20 <pool21 >out"$i" 2>log"$i" & pids+=("$!");done
    for p in "${pids[@]}";do wait "$p";done
    cat out* | LC_ALL=C sort -k1,1n -k2,2n >rows.txt
    grep -h '^edge ' log* | LC_ALL=C sort -k2,2n -k3,3n -k4,4n >edges.txt
g++ -std=c++17 -O3 -march=native control.cpp -o control
./control --test
python3 -B controls.py ./control pool21 edges.txt
./control pool21 --all <edges.txt >control.txt
g++ -std=c++17 -O3 -march=native sum.cpp -o sum
./sum <edges.txt >sum.txt 2>sum.log
sha256sum --quiet -c large.sha256
python3 -B check.py
