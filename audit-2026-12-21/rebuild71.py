from orbit_audit71 import P,data,V
from itertools import combinations as choose
import hashlib,json,concurrent.futures,functools
assert __debug__
def sha(b):return hashlib.sha256(b).hexdigest()
edges=list(choose(sorted(V),2))
quads=[tuple(choose(q,2)) for q in choose(sorted(V),4)]
@functools.cache
def stars(t):return data('stern_'+str(t))['sterne']
graphs=data('restgraphen')
def rebuild(name):
 _,t,_,i=name.split('_')
 s=stars(int(t))[int(i)]
 excluded={tuple(sorted(e)) for e in graphs[int(t)][1]}
 for w in s:excluded.update(choose(sorted(w),2))
 assert len(excluded)==46
 rows={e:[] for e in edges if e not in excluded}
 n=0
 for q in quads:
  if excluded.isdisjoint(q):
   n+=1
   for e in q:rows[e].append(n)
 clauses=[]
 for ids in rows.values():
  if not ids:clauses.append('0');continue
  clauses.append(' '.join(map(str,ids))+' 0')
  if len(ids)<=8:
   clauses.extend(f'-{a} -{b} 0' for a,b in choose(ids,2))
  else:
   prev=None
   for j,a in enumerate(ids):
    last=j==len(ids)-1
    if not last:
     n+=1;clauses.append(f'-{a} {n} 0')
    if prev:
     clauses.append(f'-{a} -{prev} 0')
     if not last:clauses.append(f'-{prev} {n} 0')
    prev=n
 expected=('p cnf %s %s\n'%(n,len(clauses))+'\n'.join(clauses)+'\n').encode()
 return expected

if __name__=='__main__':
 import sys
 from pathlib import Path
 assert __debug__
 t,i=map(int,sys.argv[1:])
 assert 0<=t<len(graphs) and 0<=i<len(stars(t))
 name=f'anchor_{t:02}_star_{i:05}'
 b=rebuild(name)
 Path(name+'.cnf').write_bytes(b)
 print(name,sha(b))
