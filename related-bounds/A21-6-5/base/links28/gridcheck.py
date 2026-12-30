"""Generate all cubic bipartite graphs with 5 or 6 vertices per side."""
import ast
from itertools import permutations
from collections import Counter

def classify(n):
    columns=[x for x in range(1<<n) if bin(x).count("1")==3]
    table=[{x:sum(1<<p[i] for i in range(n) if x>>i&1) for x in columns}
           for p in permutations(range(n))]
    def canonical(X):
        return min(tuple(sorted(q[x] for x in X)) for q in table)
    def generate(X,b):
        if len(X)==n:
            assert b==[0]*n
            yield tuple(X)
            return
        for x in columns:
            if X and x<X[-1]: continue
            c=[b[i]-((x>>i)&1) for i in range(n)]
            if min(c)<0 or max(c)>n-len(X)-1:continue
            yield from generate(X+[x],c)
    D=Counter(canonical(x) for x in generate([], [3]*n))
    if n==6:
        raw=open('runM.cpp').read().split('int G[7][6]=')[1].split('};')[0]
        G=ast.literal_eval(raw.replace('{','[').replace('}',']')+']')
    else:
        G=[]
        for line in open('grids.txt'):
            idx,m,*B=map(int,line.split())
            assert m==15 and idx==7+len(G) and len(B)==10
            assert all(x>0 and bin(x).count('1')==3 for x in B)
            for C in (B[:5],B[5:]):
                assert sum(C)==sum(set(C))==(1<<15)-1
                assert all(sum(x>>j&1 for x in C)==1 for j in range(15))
            assert all(bin(x&y).count('1')<=1 for x in B[:5] for y in B[5:])
            G.append([sum(1<<i for i,y in enumerate(B[5:]) if x&y) for x in B[:5]])
    classes=[canonical(x) for x in G]
    assert set(classes)==set(D) and len(classes)==len(D)
    print(n,'per side,',len(D),'classes, orbit sizes',[D[k] for k in classes])
classify(5)
classify(6)
