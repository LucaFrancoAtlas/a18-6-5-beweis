import itertools as I,json,hashlib,zipfile,time
from pathlib import Path
P=Path(__file__).resolve().parent
S=P.parent/'source70.zip'
assert __debug__ and hashlib.sha256(S.read_bytes()).hexdigest()=='d9f4d9e00b9352b04532f634be6ed8a4fe145255634e9cbc809503e0e8eaa250'
def bits(w):return frozenset(i for i in range(18) if w>>i&1)
def mask(b):return sum(1<<i for i in b)
def K(L,x):
 d=[sum({x,j}<=w for w in L) for j in range(18) if j!=x]
 assert sum(d)==80 and max(d)<=5
 return sum(v<5 for v in d)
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
import concurrent.futures as cf,sys
D=P/'roots'
D.mkdir(exist_ok=True)
report=(P.parent/'result70.json').read_bytes()
assert hashlib.sha256(report).hexdigest()=='6c15c33978893534cf588db07eb3bdb9d40a46c9c2fe354ea276142167a30f65'
ref={a[0]:a for a in json.loads(report)['results']}
roots={'-'.join(l.split()[:2]):l for l in zipfile.ZipFile(S).read('allroots').decode().splitlines() if l.strip()}
assert len(roots)==65 and roots.keys()==ref.keys()
M=(1<<64)-1
def mix(v):
 v=((v^(v>>30))*0xbf58476d1ce4e5b9)&M
 v=((v^(v>>27))*0x94d049bb133111eb)&M
 return v^(v>>31)
def save(p,data):
 tmp=p.with_suffix('.tmp')
 tmp.write_text(json.dumps(data,sort_keys=True))
 tmp.replace(p)
def work(key):
 global adj
 start=time.monotonic()
 r=roots[key]
 A=[frozenset([16,17,3*i,3*i+1,3*i+2]) for i in range(5)]+[bits(int(x))|{17} for x in r.split()[3:]]
 k=K(A,17)
 V=[frozenset(q)|{16} for q in I.combinations(range(16),4) if all(len((set(q)|{16})&w)<=2 for w in A)]
 adj=[sum(1<<j for j,y in enumerate(V) if len(x&y)<=2) for x in V]
 values=[mix(mask(w)) for w in V]
 n=kept=sig=0
 digest=hashlib.sha256()
 for ids in cliques((1<<len(V))-1,15):
  n+=1
  h=sum(values[i] for i in ids)&M
  sig=(sig+(((h^(h>>27))*0x94d049bb133111eb)^(h<<17)))&M
  counts=[0]*18
  for i in ids:
   for j in V[i]:counts[j]+=1
  if sum(counts[j]+int(j<15)<5 for j in range(16))<=k:
   kept+=1
   digest.update(b''.join(mask(V[i]).to_bytes(4,'little') for i in sorted(ids)))
 row=dict(root=key,second=n,retained=kept,signature=str(sig),K=k,retained_digest=digest.hexdigest(),seconds=round(time.monotonic()-start,2))
 if [n,kept,str(sig)]!=[ref[key][1],ref[key][2],ref[key][6]]:
  save(P/('mismatch-'+key+'.json'),row)
  raise ValueError(key)
 save(D/(key+'.json'),row)
 return key
if __name__=='__main__':
 import argparse
 parser=argparse.ArgumentParser()
 parser.add_argument('root',choices=['all',*roots])
 parser.add_argument('--jobs',type=int,default=1)
 args=parser.parse_args()
 with cf.ProcessPoolExecutor(args.jobs) as pool:
  for k in pool.map(work,roots if args.root=='all' else [args.root]):
   print(k,'PASS',flush=True)
