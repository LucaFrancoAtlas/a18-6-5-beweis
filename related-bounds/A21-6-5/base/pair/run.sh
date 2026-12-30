#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ -z "${PYTHONOPTIMIZE:-}" ]]
top=$PWD
python3 -B base.py fresh
cmp group.in fresh
for name in controls bridge pair weak21; do
    g++ -O3 -march=native -std=c++17 "$name.cpp" -o "$name"
done
./controls
g++ -O3 -march=native -std=c++17 ../align21/gen.cpp -o gen
    : >two.txt
    : >stats
    while read -r t y rest; do
        ./gen "$t" "$y" <pool21 >list 2>genlog
        file="strong/r$t-$y"
        ./pair "$t" "$y" 25000 <list >"$file" 2>log
        awk '{NF=8;print}' log >>stats
        awk 'NR==FNR{lines[FNR-1]=$0;next} $NF=="OPEN"{print $1,$2,$3,lines[$3]}' list "$file" |awk '{$1=$1;print}' >>two.txt
    done < "$top/strong/stats"
    cmp stats "$top/strong/stats"
./weak21 5 71 1 5 4 <pool21 >weak/res 2>log
awk 'NF==9{NF=8;print}' log >wstats
cmp wstats weak/stats
./bridge 21 <two.txt >last21
sha256sum --quiet -c large.sha256
python3 -B check.py 21
