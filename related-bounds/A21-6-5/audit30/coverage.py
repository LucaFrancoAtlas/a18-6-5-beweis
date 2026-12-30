"""Audit the local catalogues, coverage of the generator jobs and group actions."""
from collections import Counter
from itertools import combinations as choose, permutations
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit('Run with assertions enabled.')
engine = Path(sys.argv[1])
base = Path(sys.argv[2])
def data(path):
    with open(path) as f:
        for l in f:
            yield tuple(map(int,l.split()))
def mask(S):
    return sum(1<<j for j in S)
def indices(b):
    while b:
        yield (b&-b).bit_length()-1
        b &= b-1
def compose(p,q):
    return tuple(p[j] for j in q)
def move(b,p):
    return mask(p[j] for j in indices(b))
def validate(X):
    deg=[0]*20
    seen=[0]*20
    for b in X:
        assert 0<b<1<<20 and b.bit_count()==4
        for i in indices(b):
            assert not seen[i]&b
            seen[i]|=b^(1<<i)
            deg[i]+=1
    return deg

# Recompute the exact list of admissible root roles for each catalogue interval.
starts=[];rare=[]
for pos,Q in enumerate(data(base/'links28'/'reps.txt')):
    assert len(Q)==28
    deg=validate(Q)
    assert min(deg)>=3 and max(deg)<=6
    if 3 in deg:
        assert sorted(deg)==[3]+[5]*5+[6]*14
        rare.append(Q)
        starts.append(0)
    else:
        starts.append(deg.count(6))
assert len(starts)==91167 and len(rare)==15
assert set(rare)==set(data(base/'three21'/'rare.txt'))
print('templates, discarded, root roles',len(starts),len(rare),sum(starts))
brief=list(data(engine/'rows.txt'))
full=[mask(A) for A in data(base/'full21'/'links.txt')]
assert len(full)==150
pool=list(data(base/'pair'/'pool21'))
assert len(brief)==60
expected=set()
for t in range(5):
    head,*maps,L=data(engine/f'case{t}')
    u,y,z,g,swap=head
    assert u==t and 0<=y<10 and z==y+10 and swap in (0,1)
    assert L==tuple(full[30*t:30*t+30])==pool[t]
    assert validate(L)==[6]*20 and not any(b>>y&1 and b>>z&1 for b in L)
    other=sorted(set(range(20))-{y,z})
    def expand(m,flipped):
        assert sorted(m)==list(range(18))
        p=list(range(20))
        for i,a in enumerate(other):p[a]=other[m[i]]
        if flipped:p[y],p[z]=z,y
        assert {move(b,p) for b in L}==set(L)
        return tuple(p)
    assert len(maps)==g+swap
    G={expand(m,False) for m in maps[:g]}
    assert len(G)==g
    assert {compose(a,b) for a in G for b in G}==G
    if swap:
        s=expand(maps[-1],True)
        assert compose(s,s) in G
        assert {compose(s,h) for h in G}=={compose(h,s) for h in G}
    # Each first-three ordered set of images has an orbit-minimal representative.
    for side,anchor in enumerate([y,z]):
        triples=[b^(1<<anchor) for b in L if b>>anchor&1]
        images=[p for b in triples for p in permutations(indices(b))]
        assert len(images)==36
        index={p:i for i,p in enumerate(images)}
        actions={tuple(index[tuple(h[j] for j in p)] for p in images) for h in G}
        assert len(actions)==g
        def extend(prefix,H):
            if len(prefix)==3:
                yield prefix
                return
            for j in range(len(images)):
                if any(i//6==j//6 for i in prefix):continue
                if min(h[j] for h in H)<j:continue
                yield from extend(prefix+(j,),[h for h in H if h[j]==j])
        reps=list(extend((),actions))
        universe={(h[i],h[j],h[k]) for h in actions for i,j,k in reps}
        assert len(universe)==36*30*24
        print('type side group switch canonicalPrefixes coveredPrefixes',t,side,g,swap,len(reps),len(universe))
        if side and swap:continue
        for l in range(0,len(starts),9200):
            r=min(l+9200,len(starts))
            expected.add((t,side,l,r))
assert {row[:4] for row in brief}==expected
for row in brief:
    t,side,l,r,used,nroot,hits,stored,d4,d5,d6,n0,*rest=row
    assert len(rest)==5 and all(v>=0 for v in row)
    assert used==sum(v>0 for v in starts[l:r])
    assert n0==nroot==sum(starts[l:r])
    assert d4+d5+d6==stored
    if (engine/'batch').exists():
        path=engine/'batch'/f'{t}-{side}-{l}'
        assert path.stat().st_size==44*stored and list(data(str(path)+'.row'))==[row]
print('all 60 intervals, both sides or conjugating switch, and local inputs verified')
