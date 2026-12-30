"""Arithmetic certificate at 134, with explicit controls. Standard Python."""
from math import comb
from itertools import combinations
from collections import Counter
import json, re
from pathlib import Path
from atlas import plan
root = Path(__file__).resolve().parent

def require(test):
    if not test: raise ValueError('control failed')

def load(path):
    return json.loads((root/path).read_text('utf8'))

def witness(rows, n, k, t):
    for b in rows:
        require(len(b)==len(set(b))==k and set(b)<=set(range(n)))
    occ=Counter(a for b in rows for a in combinations(sorted(b),t))
    require(max(occ.values())==1 and len(occ)==comb(k,t)*len(rows))
    return occ

def bind_masks(name,rows):
    s=(root.parent/'lean'/name).read_text('utf8')
    data=json.loads(re.search(r'def blocks : List Nat := (\[.*\])',s)[1])
    require(data==[sum(2**p for p in b) for b in rows])

if __name__=='__main__':
    rows=load('q5.json')['inversive']
    require(len(rows)==130)
    witness(rows,27,6,3)
    bind_masks('Masks130.lean',rows)
    rows=load('sharp28.json')
    require(len(rows)==28)
    used=witness(rows,26,5,2)
    full=[x for x in range(26) if sum(x in row for row in rows)==6]
    missing=[p for p in combinations(full,2) if p not in used]
    require(len(missing)==3)
    require(all(any(y in used for y in combinations(x,2)) for x in combinations(range(26),5)))
    bind_masks('Sharp28.lean',rows)
    print('130 blocks pass. At 28 the sharp example has missing full pairs',missing)
    try: witness(rows[:-1]+[rows[0]],26,5,2)
    except ValueError: pass
    else: raise ValueError('corruption undetected')
    # For 134 blocks, all possible e are in [0,6].
    b=134
    E=27*30-b*6
    D=comb(27,2)*6-b*comb(6,2)
    F=comb(27,3)-b*comb(6,3)
    require((E,D,F)==(6,96,245))
    lower=2*F-5*D
    caps={0:0,1:1,2:3}
    for e in range(31):
        # 2a-x <= 2 cap if a cap exists, and <= 20-5e always.
        require(min(2*caps.get(e,13),20-5*e)<=3*e)
    require(2*lower>3*E and (lower,3*E)==(10,18))
    require(44*134==5895+1 and 5895//44==133)
    require(plan(5,1,caps)[:2]==(10,9))
    require(plan(5,1,{0:0,1:1,2:4})[:2]==(10,12))
    require(plan(5,2,caps)[:2]==(-25,18))
    require(plan(4,0,{0:0})[:2]==(12,0))
    require(28*133//7==532)
    print('Given the link lemmas: 10 <= S <= 9 at 134. Cap 4 permits 12. At 133 there is no contradiction.')
