"""Reconstruct every induced labeled link from five references, match all solver outputs."""
import json
from itertools import permutations,product,combinations
from collections import defaultdict, Counter
from pathlib import Path
import sys
def verify(B):
    assert len(B)==29 and all(len(b)==4 and b<=set(range(20)) for b in B)
    assert all(len(b&c)<=1 for b,c in combinations(B,2))
    assert all(sum(x in b for b in B)<=6 for x in range(20))
def grids_input(filename):
    grids={}
    for line in open(filename):
        i,n,*L=map(int,line.split())
        if n!=14: continue
        assert len(L)==10
        b=[frozenset(k for k in range(16) if x>>k&1) for x in L]
        assert [x for x in (14,15) if x in b[0]]==[14]
        assert set.union(set(),*b[:5])==set(range(15))
        assert set.union(set(),*b[5:])==set(range(14))|{15}
        assert all(len(S)==3 for S in b)
        assert all(len(a&c)<=1 for a,c in combinations(b,2))
        grids[i]=b
    return grids
def signature(A,B):
    return [sum((1<<j) for j,a in enumerate(A) if a&b) for b in B]
def col_matches(cols,target):
    if sorted(cols)!=sorted(target):return
    matches=[[i for i,c in enumerate(cols) if c==d] for d in target]
    for match in product(*matches):
        if len(set(match))==len(match): yield match
def projected(B,G):
    lookup=defaultdict(list)
    for i,base in G.items():
        C=signature(base[:5],base[5:])
        lookup[tuple(sorted(C))].append((i,C))
    full={k for k in range(20) if sum(k in b for b in B)==6}
    assert len(full)==16
    miss={x:(set(range(20))-set.union(set(),*(b for b in B if x in b))).pop() for x in full}
    for pq in B:
        if not pq<=full:continue
        for p,q in permutations(pq,2):
            if miss[p]==miss[q]:continue
            rows=[b-{p} for b in B if p in b and q not in b]
            cols=[b-{q} for b in B if q in b and p not in b]
            first=next(b for b in rows if miss[q] in b)
            rows.remove(first)
            for more in permutations(rows):
                R=(first,)+more
                colsig=signature(R,cols)
                for i,T in lookup[tuple(sorted(colsig))]:
                    g=G[i]
                    for perm in col_matches(colsig,T):
                        for u,v in permutations(pq-{p,q}):
                            mapping={p:18,q:19,u:16,v:17,miss[p]:15,miss[q]:14}
                            for r in range(5):
                                for c,j in enumerate(perm):
                                    for x in R[r]&cols[j]: mapping[x]=next(iter(g[r]&g[5+c]))
                            assert len(mapping)==len(set(mapping.values()))==20
                            W=tuple(sorted(sum(1<<mapping[x] for x in b) for b in B))
                            yield (i,W),tuple(mapping[k] for k in range(20))
