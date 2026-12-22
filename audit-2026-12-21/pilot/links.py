from pathlib import Path
import itertools as it,json,zipfile,hashlib
P=Path(__file__).resolve().parent
z=P.parent/'source70.zip'
assert __debug__ and hashlib.sha256(z.read_bytes()).hexdigest()=='d9f4d9e00b9352b04532f634be6ed8a4fe145255634e9cbc809503e0e8eaa250'
line,=[l for l in zipfile.ZipFile(z).read('allroots').splitlines() if l.startswith(b'23 0 ')]
X,Y=1<<17,1<<16
F=[X|Y|(7<<(3*i)) for i in range(5)]+[X|int(v) for v in line.split()[3:]]
B=[1<<i for i in range(18)]
def fits(x,L):return all((x&y).bit_count()<=2 for y in L)
def pairs(t):return [a|b for a,b in it.combinations(B,2) if a&t and b&t]
def compatible(L):return all(fits(x,L[:i]) for i,x in enumerate(L))
assert len(F)==20 and compatible(F)
def exact(c,L):
 # unique missing partner of a saturated centre with K=1
 star=[w for w in L if w&c]
 for absent in B:
  if absent==c or any(w&absent for w in star):continue
  pts=[v for v in B if v not in (absent,c)]
  U={a|b for a,b in it.combinations(pts,2)}-{p for w in star for p in pairs(w^c)}
  by={p:set() for p in U}
  masks={}
  for q in it.combinations(pts,4):
   w=sum(q)|c
   m={a|b for a,b in it.combinations(q,2)}
   if m<=U and fits(w,L):
    masks[w]=m
    for p in m:by[p].add(w)
  def dfs(u,avail):
   if not u:yield ();return
   options=min((by[p]&avail for p in u),key=len)
   for w in sorted(options):
    for tail in dfs(u-masks[w],avail-set.union(*(by[p] for p in masks[w]))):yield (w,)+tail
  yield from dfs(U,set(masks))
if __name__=='__main__':
 links=[F+list(q) for q in exact(Y,F)]
 print(len(links),flush=True)
 assert len(links)==6 and all(compatible(l) and len(l)==35 for l in links)
 (P/'links.json').write_text(json.dumps(links))
 for l in links:
  print([sum(bool(w&b) for w in l) for b in B],flush=True)

