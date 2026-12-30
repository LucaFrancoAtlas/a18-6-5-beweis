#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cmp ../links28/only3/reps.txt rare.txt
cmp ../links28/pool21 ../pair/pool21
python3 -B - <<'PY'
from itertools import combinations as C
assert __debug__
links=[list(map(int,l.split())) for l in open("rare.txt")]
assert len(links)==15 and len(set(tuple(sorted(q)) for q in links))==15
for L in links:
    assert all(0<a<1<<20 and a.bit_count()==4 for a in L)
    assert all((a&b).bit_count()<=1 for a,b in C(L,2))
    assert sorted(sum(q>>i&1 for q in L) for i in range(20))==[3]+[5]*5+[6]*14
R=[list(map(int,l.split())) for l in open("rows.txt")]
assert len(R)==71
for i,(t,r,d,m,k) in enumerate(R):
    assert i==t and 0<d<=r and m>0 and k==0
assert list(map(sum,zip(*R)))[1:]==[6958315,6262096,53204,0]
print("21, degree 3: 71 roots, 15 types, 53204 comparisons, 0 compatible")
PY
if [[ "${1:-}" == full ]]; then
    cat ../pair/pool21 rare.txt >"$d/all.in"
    g++ -O3 -march=native -std=c++17 three.cpp -o "$d/three"
    cp rows.txt "$d/reference"
    cd "$d"
    seq 0 70|xargs -P "${JOBS:-4}" -n 1 bash -c './three "$1" "$(($1+1))" 1 <all.in >o"$1" 2>log"$1"' job
    cat o[0-9]* | LC_ALL=C sort -k1,1n >combined
    cmp combined reference
fi
