"""Isomorphisms of the 28-block solutions on the 4+2 board."""
from pathlib import Path
from collections import Counter
from itertools import permutations, product, combinations
import json
root=Path(__file__).resolve().parent
def read():
    return [tuple(map(tuple,F)) for F in json.loads((root/'families.json').read_text('utf8'))]

def exceptional(B):
    degree=Counter(x for b in B for x in b)
    full=sorted(i for i,d in degree.items() if d==6)
    return sorted(set(combinations(full,2))-{p for b in B for p in combinations(b,2)})

def maps(B):
    # Source labels 0..23 are in row-major order. Missing columns are
    # i and sigma(i) in each row i. Source anchor is (24,25).
    sig=(1,2,3,0,5,4)
    for pair in exceptional(B):
        for x,y in permutations(pair):
            R=[set(b)-{x} for b in B if x in b]
            C=[set(b)-{y} for b in B if y in b]
            assert len(R)==len(C)==6
            common=[[next(iter(r&c),-1) for c in C] for r in R]
            for rows in permutations(range(6)):
                holes=[sum(1<<j for j,t in enumerate(common[r]) if t==-1) for r in rows]
                pools=[[j for j in range(6) if holes[i]&holes[sig.index(i)]&(1<<j)] for i in range(6)]
                if not all(pools):continue
                for cols in product(*pools):
                    if len(set(cols))!=6:continue
                    cells=[common[r][c] for r in rows for c in cols if common[r][c]!=-1]
                    yield tuple(cells+[x,y])

def relabel(F,pi):
    return tuple(sorted(tuple(sorted(pi[i] for i in b)) for b in F))

def compute():
    families=read()
    assert len(set(families))==len(families)==48
    reps=[]; witness=[]; sizes=[]
    for j,F in enumerate(families):
        if not any(F==relabel(families[i],p) for i in reps for p in maps(F)):
            reps.append(j)
        good=[(i,p) for p in maps(F) for i in reps if F==relabel(families[i],p)]
        assert len({i for i,p in good})==1
        witness.append(good[0]); sizes.append(len(good))
    print('representatives',reps,'number covered',Counter(i for i,p in witness),'automorphisms',Counter(sizes))
    return dict(reps=reps,witness=witness,sizes=sizes)
if __name__=='__main__':
    data=compute()
    (root/'maps.json').write_text(json.dumps(data))
