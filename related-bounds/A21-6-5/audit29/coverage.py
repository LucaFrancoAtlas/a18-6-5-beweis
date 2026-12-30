"""Check the disjoint partition of all query files in the reported scans."""
from pathlib import Path
from collections import Counter
import sys
D=Path(sys.argv[1])
def read(name,n):
    for line in (D/name).read_text().splitlines():
        row=list(map(int,line.split()))
        assert len(row)==n
        yield row
grids={}
for k,a,b,_,_,_,lists in read('make.txt',7):
    assert k not in grids
    grids[k]=28-a-b,lists
parts={}
for k,s,n in read('route.txt',3):
    assert k in grids and 5<=s<=10 and (k,s) not in parts
    parts[k,s]=n
assert len(parts)==6*len(grids)==1008
used=set();queries=passing=accepted=0
for k,s,length,lists,nodes,n,h,r in read('scan.txt',8):
    assert (length,lists)==grids[k] and nodes>0
    assert 0<=h<=n and h<=r and (h>0 or r==0)
    indexes={(k,i) for i in range(5,11)} if s==0 else {(k,s)}
    assert not used.intersection(indexes)
    assert sum(parts[x] for x in indexes)==n
    used.update(indexes)
    queries+=n
    passing+=h
    accepted+=r
assert used==parts.keys()
print(len(parts),'files', queries,'queries', passing,'nonempty',accepted,'outputs')
tot=Counter()
for line in Path('corecheck.txt').read_text().splitlines()[1:]:
    t,d,n=map(int,line.split());tot[t]+=n
assert sum(tot.values())==accepted
for line in (D/'closed.txt').read_text().splitlines():
    if line.startswith('bytype '):
        _,t,n,_=line.split()
        assert tot.pop(int(t),0)==int(n)
assert not tot
print('Core totals agree by type')
