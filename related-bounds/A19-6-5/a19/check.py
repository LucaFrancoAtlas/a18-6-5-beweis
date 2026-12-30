from itertools import combinations as choose
from collections import Counter
import sys
assert __debug__
def read(path):return [tuple(map(int,l.split())) for l in open(path)]
def validate(B):
    assert len(B)==22 and all(0<b<1<<18 and b.bit_count()==4 for b in B)
    assert all((a&b).bit_count()<=1 for a,b in choose(B,2))
def image(B,p):
    assert sorted(p)==list(range(18))
    perm=[1<<i for i in p]
    return tuple(sorted(sum(perm[i] for i in range(18) if b>>i&1) for b in B))
def run():
    R=read('reps.txt'); assert len(set(R))==len(R)==275
    T=Counter()
    for B in R:
        validate(B)
        deg=[sum(b>>i&1 for b in B) for i in range(18)]
        T[tuple(sorted(d for d in deg if d<5))]+=1
    assert T=={(3,):7,(4,4):268}
    G=read('grids.txt')
    assert len(G)==9 and [g[0] for g in G]==list(range(9))
    F=read('finish.txt');M=read('maps.txt');assert len(F)==len(M)==18557
    assert len({(i,tuple(sorted(r))) for i,*r in F})==len(F)
    assert set(m[0] for m in M)==set(range(275))
    for (i,*q),(t,*p) in zip(F,M):
        assert len(q)==12 and 0<=i<=8 and 0<=t<275
        b=q+[v|(1<<(16+j//5)) for j,v in enumerate(G[i][2:])]
        assert image(b,p)==R[t]
    A=read('aut.txt'); assert len(set(A))==len(A)==420
    for t,*p in A:
        assert 0<=t<275 and image(R[t],p)==R[t]
    for t in range(275):
        assert (t,*range(18)) in A
    print('18557 completions, 275 representatives, 420 automorphisms checked')
    for test in (R[0][1:],(R[0][1],*R[0][1:]),(7,*R[0][1:])):
        try:validate(test)
        except AssertionError:continue
        raise AssertionError('bad input accepted')
    print('3 invalid link controls rejected')
if __name__=='__main__':run()
