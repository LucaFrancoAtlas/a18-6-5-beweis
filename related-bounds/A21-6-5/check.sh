#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
export JOBS=${JOBS:-2}
[[ $# -le 1 && ( ${1:-quick} == quick || ${1:-quick} == full ) ]] || { echo 'Usage: bash check.sh [quick|full]' >&2; exit 2; }
[[ -z "${PYTHONOPTIMIZE:-}" && "$JOBS" =~ ^[1-9][0-9]*$ ]] || { echo 'Unset PYTHONOPTIMIZE and use a positive JOBS value' >&2; exit 2; }
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
top=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R base engine residual audit29 audit30 audit_scan audit_restore "$work/"
cd "$work"
(
  cd base/full21
  python3 -B source.py
  cmp links.txt "$top/base/full21/links.txt"
  cmp autos.json ../align21/autos.json
)
python3 -B - <<'PY'
from itertools import combinations
def rows(p):
    with open('base/'+p) as f:
        return [list(map(int,l.split())) for l in f]
Q=[sum(1<<p for p in r) for r in rows('full21/links.txt')]
L=[Q[i:i+30] for i in range(0,150,30)]+rows('near21/all/reps.txt')
assert len(L)==71 and L==rows('pair/pool21')==rows('links28/pool21')
for i,U in enumerate(L):
    assert len(U)==(30 if i<5 else 29)
    assert all(0<a<1<<20 and a.bit_count()==4 for a in U)
    assert all((a&b).bit_count()<=1 for a,b in combinations(U,2))
print('Checked 71 root templates')
PY
(cd base/pair; python3 -B base.py fresh; cmp group.in fresh)
(cd base/links28; python3 -B gridcheck.py)
bash base/three21/run.sh
(
  cd engine
  python3 -B prep.py
  for i in {0..4}; do cmp "case$i" "$top/engine/case$i"; done
  python3 -B check.py --summaries | cmp check.txt -
  cat check.txt
)
(cd residual; python3 -B check.py | cmp check.txt -; cat check.txt)
if [[ ${1:-quick} == full ]]; then
  (
    cd base/full21
    g++ -O3 -march=native -std=c++17 enumerate.cpp -o enumerate
    ./enumerate >enumerated.txt
    python3 -B classify.py enumerated.txt
  )
  bash base/near21/run.sh
  bash base/links28/run.sh
  bash base/all21/run.sh
  bash base/pair/run.sh
  bash base/high21/run.sh full
  bash base/three21/run.sh full
  bash engine/run.sh full
  bash residual/run.sh full
  echo 'A21 FULL OK'
else
  echo 'A21 QUICK OK (inputs and summaries only)'
fi
