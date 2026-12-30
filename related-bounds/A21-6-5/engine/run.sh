#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
top=$PWD
[[ -z "${PYTHONOPTIMIZE:-}" && "${JOBS:-4}" =~ ^[1-9][0-9]*$ ]]
[[ $# == 1 && $1 == full ]]
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
base=$(realpath ../base)
ln -s "$base" "$w/base"
mkdir "$w/engine"
cp *.cpp *.h *.py launch.sh "$w/engine/"
cd "$w/engine"
python3 -B prep.py
for i in {0..4};do cmp case"$i" "$top/case$i";done
g++ -std=c++17 -O3 -march=native end.cpp -o finish
if [[ "${1:-}" == full ]]; then
    for src in gen join;do g++ -std=c++17 -O3 -march=native "$src".cpp -o "$src";done
    bash launch.sh
    cmp rows.txt "$top/rows.txt"
    for i in {0..4};do
        ./join case"$i" pairs"$i" >join"$i".txt
        cmp join"$i".txt "$top/join$i.txt"
    done
    sha256sum --quiet -c "$top/large.sha256"
fi
for i in {0..4};do
    ./finish case"$i" pairs"$i" >end"$i".txt
    cmp end"$i".txt "$top/end$i.txt"
done
if [[ "${1:-}" == full ]]; then
    bash "$top/../audit30/run.sh" "$PWD" "$base" join
fi
python3 -B last.py 0 1 2 3 4 >last.txt
cmp last.txt "$top/last.txt"
python3 -B check.py >check.txt
cmp check.txt "$top/check.txt"
cat check.txt
echo "Degree-30 branch OK (${1:-stored})"
