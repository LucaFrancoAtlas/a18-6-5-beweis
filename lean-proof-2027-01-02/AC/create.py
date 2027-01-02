from pathlib import Path
import itertools,sys,collections
stars=[[585,1169,4385,43009], [585,4241,9249,18689], [585,4241,9249,35073]]
def support(w):return [i for i in range(16) if w>>i&1]
cols=[7<<(3*i) for i in range(5)]
def allowed(B):
 return [w for t in itertools.combinations(range(1,16),4) if (w:=sum(1<<j for j in t)) and all((w&u).bit_count()<=1 for u in cols+B)]
lookup={tuple(map(int,l.split()[2:17])):k for k,l in enumerate(Path('../Extra/Anchors.txt').read_text().splitlines()[24624:])}
class T:
 def __init__(self,U,k,acc,word,L=None,R=None,D=None):
  self.u=U;self.k=k;self.acc=acc;self.word=word;self.L=L;self.R=R;self.d=D
  self.n=1+(L.n+R.n if L else 0);self.f=1+(max(L.f,R.f) if L else 0)
  self.sol=int(k==0)+(L.sol+R.sol if L else 0)
def c(B,st):
 V=allowed(B)
 J=sorted(V); perm=[J.index(w) for w in V]
 A=[sum(1<<j for j,u in enumerate(V) if (u&w).bit_count()<=1)for w in V]
 col=sum((1<<(256*p+j))for p in range(16) for j,w in enumerate(J) if w>>p&1)
 active=[(sum(1<<j for j,u in enumerate(V) if w&u==w),x+y*16)for x,y in itertools.combinations(range(1,16),2) for w in [(1<<x)|(1<<y)]]
 active=[(m,i) for m,i in active if m]
 hits=set()
 def check(U,k,acc):
  if not k:
   pos=lookup[tuple(sorted(acc))]
   assert pos not in hits
   hits.add(pos)
   return T(U,k,acc,pos.to_bytes(2,'little'))
  P=U
  colors=[]
  for i in range(k-1):
   if not P:break
   q,x=max(active,key=lambda m:(P&m[0]).bit_count())
   colors.append(x)
   P-=P&q
  def branch(P,U):
   if not P:return T(U,k,acc,bytes([0]+colors))
   j=P.bit_length()-1;P-=1<<j;U-=1<<j
   l=check(U&A[j],k-1,[V[j]]+acc)
   r=branch(P,U)
   a,b,c,d=support(V[j]);code=a+b*16+c*256+d*4096
   bts=code.to_bytes(2,'little')+(8*len(l.word)).to_bytes(4,'little')[:3]+l.word+r.word
   return T(U+(1<<j),k,acc,bts,l,r,(a,b,c,d))
  return branch(P,U)
 root=check((1<<len(V))-1,11,B)
 assert len(hits)==[664,6690,1478][st]
 def reorder(M):return sum(1<<j for i,j in enumerate(perm) if M>>i&1)
 with open(f'Root{st}.lean','w') as f:
  print(f'''import ACBase
namespace AC.Z{st}
def C : Nat := {hex(col)}
def R : List Nat := {B}
def U : Nat := {(1<<len(V))-1}
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem sound_table : good C U (A18.prolong R) = true := by decide +kernel
#print axioms sound_table
end AC.Z{st}''',file=f)
 rows=[];names=[]
 def stmt(t):return f'Covered C fetch {t.k} {reorder(t.u)} {t.acc}'
 def emit(t,out):
  if t.n<475:
   rhs=f'.eval {t.f} {hex(int.from_bytes(t.word,"little"))} (by decide +kernel)'
  else:
   x=emit(t.L,out);y=emit(t.R,out)
   rhs='.branch '+' '.join(str(d) for d in t.d)+f' (by decide) {x} {y}'
  tag=f'p{len(out)}'
  out.append(f'theorem {tag} : {stmt(t)} := {rhs}')
  return tag
 def step(t):
  if t.n<1501:
   name=f'Branch{st}x{len(names):03}'
   names.append(name)
   out=[]
   last=emit(t,out)
   with open(name+'.lean','w') as f:
    print(f'import Root{st}\nimport Lookup\nnamespace AC.Z{st}.{name}\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192',file=f)
    print('\n'.join(out),file=f)
    print(f'#print axioms {last}\nend AC.Z{st}.{name}',file=f)
   return name+'.'+last
  x=step(t.L);y=step(t.R)
  tag=f'link{len(rows)}'
  rows.append(f'theorem {tag} : {stmt(t)} := .branch '+' '.join(str(d) for d in t.d)+f' (by decide) {x} {y}')
  return tag
 end=step(root)
 with open(f'Full{st}.lean','w') as f:
  for name in names:print(f'import {name}',file=f)
  print(f'namespace AC.Z{st}',file=f)
  print('\n'.join(rows),file=f)
  print(f'theorem valid : Covered C fetch 11 U R := {end}\n#print axioms valid\nend AC.Z{st}',file=f)
 print(st,len(V),root.n,len(hits),len(names),flush=True)
for st in (0,2,1):c(stars[st],st)
