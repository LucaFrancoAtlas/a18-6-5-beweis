from itertools import permutations, product
from collections import defaultdict, Counter
import ast
s=open('runM.cpp').read().split('int G[7][6]=')[1].split('};')[0]
G=ast.literal_eval(s.replace('{','[').replace('}',']')+']')
for i,c in enumerate(G):
    pts=[(x,y) for x,v in enumerate(c) for y in range(6) if v>>y&1]
    cols=[{y for x,y in pts if x==z} for z in range(6)]
    maps=[]
    for rev in range(2):
        ps=[(y,x) if rev else (x,y) for x,y in pts]
        for q in permutations(range(6)):
            col2=[{q[y] for x,y in ps if x==z} for z in range(6)]
            groups=[[v for v in range(6) if cols[v]==col2[x]] for x in range(6)]
            for p in product(*groups):
                if len(set(p))!=6:continue
                maps.append([pts.index((p[x],q[y])) for x,y in ps])
    stabilizers=[sum(p[v]==v for p in maps) for v in range(18)]
    v=max(range(18),key=lambda j:stabilizers[j])
    print(i,len(maps),v,stabilizers)
    with open(f'aut{i}','w') as f:
        print(v,stabilizers[v],file=f)
        for g in maps:
            if g[v]==v: print(*g,file=f)
