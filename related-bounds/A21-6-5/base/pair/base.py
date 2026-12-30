import sys
from pathlib import Path
import json
L=Path('pool21').read_text().splitlines()
A={i:g for i,g in enumerate(json.load(open('../align21/autos.json')))}
for l in open('../near21/all/aut.txt'):
 t,*p=map(int,l.split());A.setdefault(t+5,[]).append(p)
with open(sys.argv[1],'w') as f:
 for t,raw in enumerate(L):
    Q=list(map(int,raw.split()))
    print(len(A[t]),*Q,file=f)
    for p in A[t]:
      assert sorted(p)==list(range(20))
      assert {sum(1<<p[j] for j in range(20) if q>>j&1) for q in Q}==set(Q)
      print(*p,file=f)
