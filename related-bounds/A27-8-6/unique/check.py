"""Verify the permutations themselves and bind them to the complete certificate."""
from pathlib import Path
import sys, json
from collections import Counter
if not __debug__: raise SystemExit('Run without -O')
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'setcomparison'))
from compare import expanded, equal_records, record

def load(base):
    return [record(*json.loads(row)) for row in (root.parent/'setcomparison'/base).read_text('ascii').splitlines()]

def verify(rows, data):
    assert len(rows)==len(set(rows))==48
    assert data['reps']==[0] and len(data['witness'])==48
    for target,(i,perm) in zip(rows,data['witness']):
        assert i==0 and sorted(perm)==list(range(26))
        image=tuple(sorted(tuple(sorted(perm[v] for v in b)) for b in rows[i]))
        assert image==target

certified = expanded()
assert len(certified)==96
for f in ('direct.jsonl','expanded.jsonl'):
    equal_records(certified,load(f))
occ=Counter(B for shape,mark,B in certified if shape=='42')
assert len(occ)==48 and set(occ.values())=={2}
rows=sorted(occ)
assert json.loads(json.dumps(rows))==json.loads((root/'families.json').read_text('utf8'))
maps=json.loads((root/'maps.json').read_text('utf8'))
verify(rows,maps)
deg=Counter(x for b in rows[0] for x in b)
assert Counter(deg.values())=={6:10,5:16}
# Change a bijection into another bijection that exchanges unequal degrees.
p=maps['witness'][-1][1]
p[0],p[1]=p[1],p[0]
assert sorted(p)==list(range(26)) and deg[0]!=deg[1]
try: verify(rows,maps)
except AssertionError: pass
else: raise RuntimeError('corrupted isomorphism accepted')
print('PASS. 96 marked records, 48 labelled systems, one isomorphism class.')
print('All 48 maps verified. A wrong bijection of 26 points was rejected.')
