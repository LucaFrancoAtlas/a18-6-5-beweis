from orbit_audit71 import P,data,V,it,json
from collections import Counter
assert __debug__
graphs=data('restgraphen')
catalog={}
for t,(_,edges) in enumerate(graphs):
 L={tuple(sorted(e)) for e in edges}
 assert len(L)==16 and all(1<=i<j<=17 for i,j in L)
 deg=Counter(v for e in L for v in e)
 assert all(deg[v]%3==1 for v in V)
 H=sorted(v for v in V if deg[v]>1)
 for order in it.permutations(H):
  d=tuple((deg[v]-1)//3 for v in order)
  if d!=tuple(sorted(d,reverse=True)):continue
  mask=sum(1<<j for j,e in enumerate(it.combinations(order,2)) if tuple(sorted(e)) in L)
  key=(d,mask)
  assert key not in catalog or catalog[key][0]==t
  catalog[key]=(t,order)
covered=[]
for h in range(1,6):
 for d in it.product(range(1,6),repeat=h):
  if sum(d)!=5 or tuple(sorted(d,reverse=True))!=d:continue
  pairs=list(it.combinations(range(h),2))
  for mask in range(1<<len(pairs)):
   count=[1+3*x for x in d]
   for i,(a,b) in enumerate(pairs):
    if mask>>i&1:count[a]-=1;count[b]-=1
   rest=17-h-sum(count)
   if min(count)<0 or rest<0 or rest%2:continue
   t,order=catalog[d,mask]
   covered.append(dict(d=d,mask=mask,core_image=order,representative=t,anchor=2*mask.bit_count()-h>=5))
assert len(covered)==len(catalog)==901
assert len(set(x['representative'] for x in covered))==48
anchors=set(x['representative'] for x in covered if x['anchor'])
assert anchors=={x['type'] for x in json.loads((P/'orbit_audit71.json').read_text())['results']}
(P/'core_cover71.json').write_text(json.dumps(covered))
print('PASS',len(covered),sum(x['anchor'] for x in covered),len(anchors))
