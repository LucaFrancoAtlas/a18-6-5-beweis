import json,zipfile,hashlib,itertools as it,functools
from pathlib import Path
assert __debug__
P=Path(__file__).resolve().parent
z=zipfile.ZipFile(P/'source71.zip')
def data(n):return json.loads(z.read(next(a for a in z.namelist() if a.endswith('/'+n+'.json'))))
V=set(range(1,18))
def audit(t,L):
 d=data('stern_'+str(t)); u=d['u0']; reps=d['sterne']
 N={i:{v for v in V if tuple(sorted((i,v))) in L} for i in V}
 assert len(N[u])==1 and len(L)==16
 M=V-{u}-N[u]; H=sorted(i for i in V if len(N[i])>1)
 leaves={i:sorted(N[i]-set(H)-{u}) for i in H}
 pairs=sorted((i,j) for i,j in L if i in M and j in M and len(N[i])==len(N[j])==1)
 gens=[]
 def add(mapping):
  p={i:mapping.get(i,i) for i in V}
  assert p[u]==u and set(p.values())==V and {tuple(sorted((p[i],p[j]))) for i,j in L}==L
  if any(p[i]!=i for i in M):gens.append(p)
 for a in leaves.values():
  for i,j in zip(a,a[1:]):add({i:j,j:i})
 for i,j in pairs:add({i:j,j:i})
 for a,b in zip(pairs,pairs[1:]):add(dict(zip(a+b,b+a)))
 group={tuple(H)}
 for q in it.permutations(H):
  if q in group:continue
  p=dict(zip(H,q))
  if any(len(leaves[i])!=len(leaves[p[i]]) or (u in N[i])!=(u in N[p[i]]) or {p[v] for v in N[i] if v in H}!=N[p[i]]&set(H) for i in H):continue
  for i in H:p.update(zip(leaves[i],leaves[p[i]]))
  add(p)
  for a in list(group):
   x=a
   while True:
    x=tuple(p[i] for i in x)
    if x in group:break
    group.add(x)
 triples=[b for b in it.combinations(sorted(M),3) if not L.intersection(it.combinations(b,2))]
 index={b:i for i,b in enumerate(triples)}
 masks=[sum(1<<v for v in b) for b in triples]
 by={1<<v:[m for m in masks if m&(1<<v)] for v in M}
 @functools.cache
 def count(s):
  if not s:return 1
  return sum(count(s^m) for m in by[s&-s] if m&s==m)
 total=count(sum(1<<v for v in M))
 maps=[[index[tuple(sorted(p[v] for v in b))] for b in triples] for p in gens]
 seen=set()
 for st in reps:
  assert len(st)==5 and all(len(w)==4 and u in w for w in st)
  start=tuple(sorted(index[tuple(sorted(set(w)-{u}))] for w in st))
  assert len(set().union(*(triples[i] for i in start)))==15
  assert start not in seen,(t,start)
  todo=[start];seen.add(start)
  for a,b,c,d1,e in todo:
   for m in maps:
    k=tuple(sorted((m[a],m[b],m[c],m[d1],m[e])))
    if k not in seen:seen.add(k);todo.append(k)
 assert len(seen)==total,(t,len(seen),total)
 return dict(type=t,representatives=len(reps),reached=len(seen),independent_count=total,generators=[[p[i] for i in sorted(V)] for p in gens])
if __name__=='__main__':
 results=[]
 for t,(_,edges) in enumerate(data('restgraphen')):
  L={tuple(sorted(e)) for e in edges}
  H={v for v in V if sum(v in e for e in L)>1}
  if 2*sum(set(e)<=H for e in L)-len(H)<5:continue
  r=audit(t,L);results.append(r);print(t,r['reached'],flush=True)
 totals=(len(results),sum(r['representatives'] for r in results),sum(r['reached'] for r in results))
 assert totals==(23,39176,4726816),totals
 (P/'orbit_audit71.json').write_text(json.dumps(dict(totals=totals,results=results),indent=1))
 print('PASS',totals)
