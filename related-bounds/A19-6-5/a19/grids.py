from itertools import combinations_with_replacement,permutations
from collections import Counter
import sys
def canonical(R):
    cols=[sum(((row>>i)&1)<<p for p,row in enumerate(R)) for i in range(5)]
    return min(tuple(sorted(sum(((c>>j)&1)<<k for k,j in enumerate(P)) for c in cols)) for P in permutations(range(5)))
good={}
counts=Counter()
for R in combinations_with_replacement([x for x in range(32) if x.bit_count() in [2,3]],5):
    rows=sorted(x.bit_count() for x in R)
    if rows[1]!=3 or sorted(sum(x>>j&1 for x in R) for j in range(5))!=rows:continue
    C=canonical(R)
    if C not in good:good[C]=R
    counts[C]+=1
for i,(c,r) in enumerate(good.items()):
    m=[0]*10
    k=0
    for a in range(5):
        for b in range(5):
            if r[a]>>b&1:
                m[a]|=1<<k;m[5+b]|=1<<k;k+=1
    nn=k
    for j in range(10):
        if m[j].bit_count()==2:m[j]|=1<<k;k+=1
    assert k in [15,16]
    print(i,nn,*m)
    print(i,nn,r,counts[c],file=sys.stderr)
