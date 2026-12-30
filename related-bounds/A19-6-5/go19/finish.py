"""Reconstruct the four stars and bound the number of blocks still addable."""
from itertools import combinations as choose
from collections import Counter
import glob,sys
def bits(m): return [v for v in range(19) if m>>v&1]
def triples(m):
    return [sum(1<<j for j in c) for c in choose(bits(m),3)]
def validate(blocks):
    assert all(0<b<1<<19 and b.bit_count()==5 for b in blocks)
    assert len({q for b in blocks for q in triples(b)})==len(blocks)*10
def coloring(C):
    def ok(b,c):return (b&c).bit_count()<=2
    adj={b:{c for c in C if ok(b,c)} for b in C}
    groups=[]
    for b in sorted(C,key=lambda b:(-len(adj[b]),b)):
        for S in groups:
            if S.isdisjoint(adj[b]):S.add(b);break
        else:groups.append({b})
    assert sorted(x for g in groups for x in g)==sorted(C)
    assert all(not ok(b,c) for g in groups for b,c in choose(g,2))
    return groups
def reduce(t,r,refs):
    F=[{b|(1<<18) for b in refs[t]}]+[set(r[j:j+22]) for j in range(0,len(r),22)]
    assert len(F)==4 and all(len(g)==22 for g in F)
    B=set.union(*F); validate(B)
    centers=[]
    for g in F:
        m=(1<<19)-1
        for b in g:m&=b
        assert m.bit_count()==1 and g=={b for b in B if b&m}
        centers+=bits(m)
    assert len(set(centers))==4 and centers[0]==18
    remaining=[v for v in range(19) if v not in centers]
    T={q for b in B for q in triples(b)}
    C=[sum(1<<i for i in v) for v in choose(remaining,5)]
    C=[b for b in C if T.isdisjoint(triples(b))]
    assert C==[sum(1<<i for i in v) for v in choose(range(19),5) if all((sum(1<<i for i in v)&b).bit_count()<=2 for b in B)]
    groups=coloring(C)
    print(t,centers,len(B),len(C),len(groups),len(B)+len(groups))
    return B,C,groups
if __name__=='__main__':
    refs=[list(map(int,l.split())) for l in open('../a19/reps.txt')]
    for file in sorted(glob.glob('redo/tri.*')):
        for l in open(file):
            if l.startswith('triangle'):
                t,i,j,u,*r=map(int,l.split()[1:])
                reduce(t,r,refs)
