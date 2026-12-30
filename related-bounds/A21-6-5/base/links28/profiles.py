"""Recompute all degree profiles in both disjoint families."""
from collections import Counter
d=Counter()
for i,line in enumerate(open("reps.txt")):
    rows=list(map(int,line.split()))
    used=[0]*20
    for q in rows:
        assert 0<q<(1<<20) and q.bit_count()==4
        s=q
        while s:
            x=(s&-s).bit_length()-1
            r=q^(1<<x)
            assert not r&used[x]
            used[x]|=r
            s&=s-1
    assert len(rows)==28
    v=[n.bit_count()//3 for n in used]
    assert 3<=min(v)<=max(v)==6
    f=sum(1<<j for j,t in enumerate(v) if t==6)
    M=any((f&~(used[j]|1<<j)) for j,t in enumerate(v) if t==6)
    assert M==(i<73982)
    d[tuple(v.count(j) for j in (3,4,5,6)), M]+=1
print("d3 d4 d5 d6 M S total")
for k in sorted({k for k,m in d}):
    print(*k,d[k,True],d[k,False],d[k,True]+d[k,False])
