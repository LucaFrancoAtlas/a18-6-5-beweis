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
mkdir "$w/residual"
cp *.cpp *.h *.py "$w/residual/"
cd "$w/residual"
if [[ "${1:-}" == full ]]; then
    for src in prep subtract make route scan close;do g++ -std=c++17 -O3 -march=native "$src".cpp -o "$src";done
    mkdir bucket db stats pending
    seq 5 70 |xargs -n1 -P "${JOBS:-4}" bash -c 'if [ "$1" != 29 ];then ./prep "$1" "$(($1+1))" 1 <../base/pair/pool21 >s"$1" 2>log"$1";fi' go
    cat s[0-9]*|sort -k1,1n -k2,2n >prep.txt
    cmp prep.txt "$top/prep.txt"
    echo 'Matched prep'
    seq 5 7|xargs -n1 -P "${JOBS:-4}" bash -c './subtract "$1" 3 <../base/pair/pool21 >sub"$1"' go
    cat sub[5-7]|sort -k1,1n -k2,2n >subtract.txt
    cmp subtract.txt "$top/subtract.txt"
    echo 'Matched correction'
    ./make <../base/links28/reps.txt >make.txt
    cmp make.txt "$top/make.txt"
    echo 'Matched database'
    seq 5 10|xargs -n1 -P "${JOBS:-4}" bash -c './route "$1" 6 bucket >c"$1" 2>lc"$1"' go
    cat c[0-9]*|sort -k1,1n -k2,2n >route.txt
    cmp route.txt "$top/route.txt"
    python3 -B jobs.py >jobs
    cmp jobs "$top/jobs"
    echo 'Matched routes'
    xargs -P "${JOBS:-4}" -n 2 bash -c './scan "$1" "$2" >stats/o"$1"-"$2" 2>stats/l"$1"-"$2"' go <jobs
    cat stats/o*|sort -k1,1n -k2,2n >scan.txt
    cmp scan.txt "$top/scan.txt"
    ./close <scan.txt >closed.txt
    cmp closed.txt "$top/closed.txt"
    sha256sum --quiet -c "$top/large.sha256"
    echo 'Matched all 123026 labelled cores'
    BASE="$base" RESIDUAL="$PWD" bash "$top/../audit29/run.sh" full
    bash "$top/../audit_scan/run.sh" verify "$PWD" > reverse.log
    tail -1 reverse.log
    bash "$top/../audit_restore/run.sh" "$PWD"
fi
python3 -B last.py >last.out
cmp last.out "$top/last.txt"
python3 -B check.py >check.out
cmp check.out "$top/check.txt"
cat check.out
echo "Two degree-29 centres OK (${1:-stored})"
