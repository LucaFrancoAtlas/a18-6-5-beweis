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
def mapped(A,x,pat):
    y=(x+10)%20
    rows=[set(B)-{x} for B in A if x in B]
    cols=[set(B)-{y} for B in A if y in B]
    others=[B for B in A if x not in B and y not in B]
    assert len(rows)==len(cols)==6 and len(others)==18
    table=[[list(r & c) for r in rows] for c in cols]
    assert all(len(e)<=1 for row in table for e in row)
    found=0
    for p in permutations(range(6)):
        groups=defaultdict(list)
        for j,w in enumerate(table):
            mask=sum(bool(w[r])<<i for i,r in enumerate(p))
            groups[mask].append(j)
        sig=tuple(sorted(k for k,g in groups.items() for _ in g))
        if sig not in pat: continue
        idx=pat.index(sig)
        for order in product(*(permutations(groups[code]) for code in sorted(groups))):
            points=[table[c][r][0] for group in order for c in group for r in p if table[c][r]]
            assert len(set(points))==len(points)==18
            bits={v:1<<i for i,v in enumerate(points)}
            yield idx,tuple(sorted(sum(bits[v] for v in b) for b in others))
            found+=1
    assert found>0
def check(path):
    pat=graphs()
    assert len(pat)==7
    expected=[set() for _ in pat]
    rows=[tuple(map(int,l.split())) for l in open('links.txt')]
    assert len(rows)==150
    for d in range(5):
        A=rows[30*d:30*(d+1)]
        assert all(len(B)==4 and tuple(sorted(set(B)))==B and min(B)>=0 and max(B)<20 for B in A)
        assert Counter(p for B in A for p in combinations(B,2)) == Counter((i,j) for i,j in combinations(range(20),2) if j-i!=10)
        for x in range(20):
            for idx,part in mapped(A,x,pat):expected[idx].add(part)
    observed=[set() for _ in pat]
    idx=-1
    for line in Path(path).read_text().splitlines():
        if line.startswith('# '):
            idx+=1
            assert tuple(map(int,line[2:].split()))==(idx,*pat[idx])
        else:
            part=tuple(sorted(map(int,line.split())))
            assert idx>=0 and len(part)==18 and part not in observed[idx]
            observed[idx].add(part)
    assert idx==6
    for k,g in enumerate(pat):
        print(g, len(observed[k]), len(expected[k]))
        assert observed[k]==expected[k]
    print('All labelled completions agree with the five input types.')
if __name__=='__main__': check(sys.argv[1])
