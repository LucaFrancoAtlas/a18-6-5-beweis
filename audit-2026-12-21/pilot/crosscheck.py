import itertools as I,json,hashlib,zipfile,time
from pathlib import Path
P=Path(__file__).resolve().parent
S=P.parent/'source70.zip'
assert __debug__ and hashlib.sha256(S.read_bytes()).hexdigest()=='d9f4d9e00b9352b04532f634be6ed8a4fe145255634e9cbc809503e0e8eaa250'
r,=[s for s in zipfile.ZipFile(S).read('allroots').decode().splitlines() if s.split()[:2]==['23','0']]
def bits(w):return frozenset(i for i in range(18) if w>>i&1)
def mask(b):return sum(1<<i for i in b)
A=[frozenset([16,17,3*i,3*i+1,3*i+2]) for i in range(5)]+[bits(int(x))|{17} for x in r.split()[3:]]
def K(L,x):
 d=[sum({x,j}<=w for w in L) for j in range(18) if j!=x]
 assert sum(d)==80 and max(d)<=5
 return sum(v<5 for v in d)
assert K(A,17)==1
V=[frozenset(q)|{16} for q in I.combinations(range(16),4) if all(len((set(q)|{16})&w)<=2 for w in A)]
adj=[sum(1<<j for j,y in enumerate(V) if len(x&y)<=2) for x in V]
def cliques(p,k):
 if not k:yield ();return
 if p.bit_count()<k:return
 left=p
 for _ in range(k-1):
  if not left:return
  q=left
  while q:
   b=q&-q
   left^=b
   q &= ~(adj[b.bit_length()-1] | b)
 while left:
  b=left&-left
  left^=b
  p^=b
  i=b.bit_length()-1
  for t in cliques(p&adj[i],k-1):yield (i,)+t
found=set()
for n,ids in enumerate(cliques((1<<len(V))-1,15),1):
 L=A+[V[i] for i in ids]
 if K(L,16)>1:continue
 assert all(len(a&b)<=2 for a,b in I.combinations(L,2))
 assert set.union(*map(set,L))==set(range(18))-{15}
 assert all(any({x,y}<=w for w in L) for x,y in I.combinations(set(range(18))-{15},2))
 found.add(tuple(sorted(map(mask,L))))
assert n==41076 and len(found)==6
assert found=={tuple(sorted(l)) for l in json.loads((P/'links.json').read_text())}
out=dict(root='23-0',second=n,retained=len(found),missing=15,pairs_per_case=136,scope='Conditional on degree cap 20 and maximum K=1')
(P/'verified.json').write_text(json.dumps(out,indent=2))
print(out)

