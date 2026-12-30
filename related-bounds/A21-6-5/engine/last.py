"""Rebuild exceptional rows in the original 21 coordinates and colour the extensions."""
from itertools import combinations as C
from pathlib import Path
import sys
def bits(b):return {j for j in range(21) if b>>j&1}
def unions(P):return sum(1<<j for j in P)
def read(line):return list(map(int,line.split()))
def bound(S,need):
    sets=[]
    for b in S:
        for cls in sets:
            if all((q&b).bit_count()>=3 for q in cls):
                cls.append(b);break
        else:sets.append([b])
    if len(sets)<need:return len(sets),1
    u=max(S,key=lambda a:sum((b&a).bit_count()>2 for b in S))
    u1,n1=bound([b for b in S if b!=u],need)
    if u1>=need:return u1,n1+1
    u2,n2=bound([b for b in S if (b&u).bit_count()<=2],need-1)
    return max(u1,u2+1),n1+n2+1
def check(t,src):
    f=Path('case'+str(t)).read_text().splitlines();_,y,z,*_=read(f[0])
    blocks={u|(1<<20) for u in read(f[-1])}
    rest=sorted(set(range(20))-{y,z})
    table=[0]
    for k in [3,4]:
        table.extend(sorted(unions(c)for c in C(rest,k)))
    for i,l in enumerate(open(src)):
        if not l.startswith("open"):continue
        d,*data=read(l[4:]);assert len(data)==44
        A=set(blocks)
        for j,h in enumerate((y,z)):
            for pos,b in enumerate(data[22*j:22*j+22]):
                w=table[b]|(1<<h)
                if pos<d:w|=(1<<y)|(1<<z)
                A.add(w)
        assert all(w.bit_count()==5 for w in A) and len(A)==74-d
        D={v:sum(b>>v&1 for b in A) for v in range(21)}
        assert D[y]==D[z]==28 and D[20]==30
        T={tuple(c)for b in A for c in C(sorted(bits(b)),3)}
        assert len(T)==10*len(A)
        R=[unions(q) for q in C(rest,5) if all(t not in T for t in C(q,3))]
        for v in sorted(rest,key=lambda p:sum(b>>p&1 for b in R)+4*D[p]):
            left=[b for b in R if b>>v&1]
            cap,n=bound(left,28-D[v])
            if cap+D[v]<28:
                print(t,i,v,D[v],len(left),cap,n);break
        else:raise ValueError((t,i,"open"))
if __name__=="__main__":
    assert __debug__
    for arg in sys.argv[1:]:check(int(arg),'end'+arg+'.txt')
