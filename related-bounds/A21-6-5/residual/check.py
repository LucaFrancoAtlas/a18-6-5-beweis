"""Reconcile the initial pairs with the larger high-point enumeration."""
from pathlib import Path
from collections import Counter
import sys
assert __debug__
D=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
B=Path(sys.argv[2]) if len(sys.argv)>2 else Path('../base')
def read(p):
    for line in p.read_text().splitlines():
        yield tuple(map(int,line.split()))
pool=list(read(B/'pair/pool21'))
assert len(pool)==71
roles={}
for t,V in enumerate(pool):
    if t<5 or t==29:continue
    for y in range(20):
        common=[b for b in V if b>>y&1]
        if len(common)!=6: continue
        z,=[i for i in range(20) if not any(b>>i&1 for b in common)]
        roles[t,y]=z
assert len(roles)==1040
older={(t,y):(raw,n) for t,step,y,raw,n,*_ in read(B/'all21/rows.txt') if (t,y) in roles}
assert older.keys()==roles.keys()
sub={}
for t,y,r,n in read(D/'subtract.txt'):
    assert (t,y) not in sub and r>=n>=0
    sub[t,y]=(r,n)
assert sub.keys()=={p for p in roles if p[0]<29}
def check(rows):
    seen=set()
    counts=Counter()
    for t,y,z,r,n,aa,ab,ba,bb in rows:
        k=t,y
        assert k not in seen and roles[k]==z
        seen.add(k)
        assert r>=n==aa+ab+ba+bb and min(aa,ab,ba,bb)>=0
        assert (r+sub.get(k,(0,0))[0],n+sub.get(k,(0,0))[1])==older[k]
        counts[18]+=aa
        counts[17]+=ab+ba
        counts[16]+=bb
    assert seen==roles.keys()
    return counts
a=list(read(D/'prep.txt'))
counts=check(a)
for bad in (a[:-1],a[:-1]+a[:1],a[:1]+a):
    try: check(bad)
    except AssertionError: pass
    else: raise ValueError('corruption went unnoticed')
tot=Counter()
for key,part,L,lists,nodes,n,h,r in read(D/'scan.txt'):
    tot[L,0]+=n;tot[L,1]+=h;tot[L,2]+=r
for L in [16,17,18]:
    x,y,z=[tot[L,i] for i in range(3)]
    assert counts[L]==x
    print(L,x,y,z)
assert sum(counts.values())==6323070
print('All 1040 positions reconciled, including the removed type. Missing and repeated rows rejected.')
