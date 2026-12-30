"""Reproduce the geometry of the five links independently of their literature status."""
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
from pathlib import Path
import sys
if not __debug__: raise RuntimeError("Enable assertions.")
def graphs():
    """Columns of a 6x6 cubic bipartite graph. Its first column may use rows 012."""
    triples=list(combinations(range(6),3))
    def extend(residual, columns, start):
        left=6-len(columns)
        if left==0:
            assert not any(residual)
            # Sorting columns identifies their permutations. Try every row permutation.
            yield min(tuple(sorted(sum((x in c)<<k for k,x in enumerate(P)) for c in columns)) for P in permutations(range(6)))
            return
        for j in range(start,len(triples)):
            col=triples[j]
            rem=[a-int(i in col) for i,a in enumerate(residual)]
            if min(rem)>=0 and max(rem)<left: yield from extend(rem,columns+[col],j)
    return sorted(set(extend([2,2,2,3,3,3],[(0,1,2)],0)))

from cross_base import projected,grids_input,verify
import re
def mapmiss(B,pat):
    full={x for x in range(20) if sum(x in b for b in B)==6}
    for x in sorted(full):
        leftover=set(range(20))-set.union(set(),*(b for b in B if x in b))
        assert len(leftover)==1
        y=leftover.pop()
        if y not in full: continue
        rows=[b-{x} for b in B if x in b]
        cols=[b-{y} for b in B if y in b]
        table=[[list(r & c) for r in rows] for c in cols]
        assert all(len(e)<=1 for row in table for e in row)
        for p in permutations(range(6)):
            groups=defaultdict(list)
            for j,w in enumerate(table):
                mask=sum(bool(w[r])<<i for i,r in enumerate(p))
                groups[mask].append(j)
            sig=tuple(sorted(k for k,g in groups.items() for _ in g))
            if sig not in pat: continue
            idx=pat.index(sig)
            for order in product(*(permutations(groups[code]) for code in sorted(groups))):
                points=[table[c][r][0] for group in order for c in group for r in p if table[c][r]]+[y,x]
                assert len(set(points))==len(points)==20
                bits={v:1<<i for i,v in enumerate(points)}
                yield idx,tuple(sorted(sum(bits[v] for v in b) for b in B))
def main():
    types=[tuple(map(int,l.split())) for l in open('all/reps.txt')]
    aut=defaultdict(set)
    for l in open('all/aut.txt'):
        idx,*p=map(int,l.split())
        assert sorted(p)==list(range(20)) and tuple(p) not in aut[idx]
        assert tuple(sorted(sum(1<<p[j] for j in range(20) if b>>j&1) for b in types[idx]))==types[idx]
        aut[idx].add(tuple(p))
    pat=graphs(); G=grids_input('grids.txt')
    assert len(G)==len(pat)==7
    source=Path('miss.cpp').read_text()
    raw=source.split('int G[7][6]=')[1].split('};')[0]
    assert list(map(int,re.findall('[0-9]+',raw)))==[v for c in pat for v in c]
    result={}
    tally=Counter()
    for idx,T in enumerate(types):
        B=[frozenset(v for v in range(20) if b>>v&1) for b in T]
        verify(B)
        expected=Counter(mapmiss(B,pat))
        star=not expected
        if star: expected=Counter(key for key,p in projected(B,G))
        assert expected and set(expected.values())=={len(aut[idx])}
        for (i,key),val in expected.items():
            assert key not in result
            result[key]=(idx,star)
            tally[star,i]+=1
        print(idx,'S' if star else 'M',len(aut[idx]),len(expected))
    maps=open('all/maps.txt')
    for s,path in [(False,'rawM'),(True,'rawF')]:
        for line in open(path):
            blocks=tuple(map(int,line.split()))
            key=tuple(sorted(blocks))
            idx,*pi=map(int,next(maps).split())
            assert result.pop(key)==(idx,s)
            assert sorted(pi)==list(range(20))
            assert tuple(sorted(sum(1<<pi[k] for k in range(20) if b>>k&1) for b in blocks))==types[idx]
    assert not result and not maps.read()
    print('Nonisomorphic classes',len(types),'verified automorphisms',sum(map(len,aut.values())))
    for side in [False,True]:print(side,[tally[side,i] for i in range(7)])
if __name__=='__main__':main()
