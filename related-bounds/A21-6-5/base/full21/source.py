# Mathematical data transcribed from table 1 of Kreher et al., A note on {4}-GDDs of type 2^10.
from itertools import combinations as choose
from collections import Counter
def perm(*cycs):
    p=list(range(20))
    for c in cycs:
        for i,v in enumerate(c): p[v]=c[(i+1)%len(c)]
    assert sorted(p)==list(range(20))
    return tuple(p)
all_data = [
 (8,perm((0,3,1,2),(4,17,5,16),(6,14,7,15),(8,18),(10,13,11,12)),
    perm((0,16,1,17),(2,4,3,5),(6,11,7,10),(8,18),(9,19),(12,14,13,15)),
    [(6,7,8,19),(0,8,15,17),(0,6,11,14),(0,4,13,19),(0,1,2,3)]),
 (12,perm((0,3),(1,2),(6,7),(8,9),(10,13),(11,12),(16,17),(18,19)),
     perm((0,1,2),(4,7,8),(5,6,9),(10,11,12),(14,17,18),(15,16,19)),
     [(4,11,12,15),(4,5,16,17),(0,15,17,18),(0,5,7,8),(0,4,13,19),(0,1,2,3)]),
 (16,perm((0,2),(1,3),(4,5),(8,19),(9,18),(10,12),(11,13),(14,15)),
     perm((0,4,2,16,1,5,3,17),(6,11,15,13,7,10,14,12),(8,19,18,9)),
     [(6,7,8,19),(0,6,11,14),(0,4,13,19),(0,1,2,3)]),
 (72,perm((0,9,17,13),(1,16,14,15),(3,10,19,7),(4,5,11,6),(8,18)),
     perm((0,3,1,2),(4,17,5,16),(6,14,7,15),(9,19),(10,13,11,12)),
     [(0,8,12,17),(0,1,2,3)]),
 (720,perm((0,6,17,4,8,9,12,1),(2,11,10,16,7,14,18,19),(3,15,13,5)),
     perm((0,5,8,4,1),(2,7,6,3,9),(10,15,18,14,11),(12,17,16,13,19)),
     [(0,1,2,3)])
]
def develop(n,a,b,base):
    group={tuple(range(20))}
    while True:
        t={tuple(f[v] for v in g) for g in group for f in [a,b]}
        if t<=group: break
        group |= t
    assert len(group)==n, (n,len(group))
    blocks=sorted({tuple(sorted(g[x] for x in B)) for g in group for B in base})
    counts=Counter(p for B in blocks for p in choose(B,2))
    print(n,len(group),len(blocks),len(counts),[p for p in choose(range(20),2) if not counts[p]])
    assert len(blocks)==30 and all(counts[i,j]==int(j!=i+10) for i,j in choose(range(20),2))
    assert all(sum(x in B for B in blocks)==6 for x in range(20))
    assert not any(len(set().union(*C))==20 for C in choose(blocks,5))
    return blocks,sorted(group)
if __name__=='__main__':
    import json
    data=[develop(*t) for t in all_data]
    with open('links.txt','w') as f:
        for bs,g in data:
            for B in bs: print(*B,file=f)
    with open('links.json','w') as f: json.dump([bs for bs,g in data],f)
    with open('autos.json','w') as f: json.dump([g for bs,g in data],f)
