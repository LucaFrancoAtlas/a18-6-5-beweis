"""Audit the coverage of the partner positions, orbit maps and the exception lists."""
from collections import defaultdict, Counter
from pathlib import Path
import json,sys
def read(name):return [list(map(int,l.split())) for l in open(name)]
def degree(Q,v):return sum(u>>v&1 for u in Q)
def verify(n):
    if n==21:
        L=read('pool21');G={i:v for i,v in enumerate(json.load(open('../align21/autos.json')))}
        for t,*p in read('../near21/all/aut.txt'):G.setdefault(t+5,[]).append(p)
        records=read('../all21/rows.txt')
    assert len(records)==len(L)*(n-1)
    sizes={(t,y):w for t,h,y,r,w,*_ in records}
    expected=set();covered=0;by=Counter()
    for t,Q in enumerate(L):
        for p in G[t]:
            assert sorted(p)==list(range(n-1))
            assert {sum(1<<p[j] for j in range(n-1) if b>>j&1) for b in Q}==set(Q)
        assert list(range(n-1)) in G[t]
        for y in range(n-1):
            d=degree(Q,y)
            if n==21 and t>=5 and d==6:continue
            u=min(p[y] for p in G[t])
            assert min(p[u] for p in G[t])==u and degree(Q,u)==d
            assert sizes[t,y]==sizes[t,u]
            expected.add((t,u));covered+=sizes[t,y]
            by[d]+=sizes[t,y]
    if n==21:
        assert len(expected)==222
        assert covered==789540+239793+20
        tasks=read('strong/stats')+read('weak/stats');idx={};flagged=set()
        for t,y,num,kept,full,tests,nodes,missed in tasks:
            assert (t,y) in expected;expected.remove((t,y))
            assert sizes[t,y]==num>=kept>=full>=0
            idx[t,y]=[num,kept,full,tests,nodes,missed]
        assert not expected
        counts=defaultdict(Counter);seen=set()
        for src in list(sorted(Path('strong').glob('r*')))+[Path('weak/res')]:
            for l in open(src):
                row=l.split();op=row[-1]=='OPEN'
                t,y,i,k,v,*F=map(int,row[:-1] if op else row)
                assert (t,y) in idx and 0<=i<idx[t,y][0] and (t,y,i) not in seen
                seen.add((t,y,i))
                assert ((t<5 and k in (2,3))or(t>=5 and k==1))
                assert len(F)==len(set(F)) and all(0<=a<19 for a in F)
                assert (len(F)<k if op else len(F)==k)
                counts[t,y].update(dict(kept=1,full=int(k==3),nodes=v,missed=int(op)))
                if op:flagged.add((t,y,i))
        assert flagged=={tuple(r[:3]) for r in read('two.txt')} and len(flagged)==2
        for pos,(n0,kept,full,tests,nodes,missed) in idx.items():
            assert [counts[pos][v] for v in ['kept','full','nodes','missed']]==[kept,full,nodes,missed]
        print(n,len(tasks),covered,len(seen),len(flagged),by)
if __name__=='__main__':
    assert __debug__
    verify(21)

