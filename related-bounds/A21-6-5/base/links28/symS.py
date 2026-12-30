from itertools import permutations, product
from collections import defaultdict, Counter
for row in open("grids.txt"):
    i,m,*A=map(int,row.split())
    if m!=15: continue
    pts=[(next(x for x in range(5) if A[x]>>j&1),next(y for y in range(5) if A[5+y]>>j&1)) for j in range(15)]
    cols=[{y for x,y in pts if x==z} for z in range(5)]
    maps=[]
    for rev in range(2):
        ps=[(y,x) if rev else (x,y) for x,y in pts]
        for q in permutations(range(5)):
            col2=[{q[y] for x,y in ps if x==z} for z in range(5)]
            groups=[[v for v in range(5) if cols[v]==col2[x]] for x in range(5)]
            for p in product(*groups):
                if len(set(p))!=5:continue
                for uv in ([16,17],[17,16]):
                    maps.append([pts.index((p[x],q[y])) for x,y in ps]+[15]+uv)
    stabilizers=[sum(p[v]==v for p in maps) for v in range(18)]
    print(i,len(maps),stabilizers)
    with open(f'aut{i}','w') as f:
        print(15,len(maps),file=f)
        for g in maps:print(*g,file=f)
