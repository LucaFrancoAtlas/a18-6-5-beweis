from pathlib import Path
import json
L=[list(map(int,l.split())) for l in open('../base/pair/pool21')][:5]
A=json.load(open('../base/align21/autos.json'))
for t,y in enumerate([8,0,8,8,0]):
 z=y+10
 O=[i for i in range(20) if i not in (y,z)]
 G=[[O.index(p[i]) for i in O] for p in A[t] if p[y]==y and p[z]==z]
 switch=next(([O.index(p[i]) for i in O]for p in A[t] if p[y]==z and p[z]==y),None)
 assert all(len(set(g))==18 for g in G)
 with open('case'+str(t),'w')as f:
    print(t,y,z,len(G),int(switch is not None),file=f)
    for g in G:print(*g,file=f)
    if switch:print(*switch,file=f)
    print(*L[t],file=f)
