from itertools import combinations as C
import sys
def bits(b):return [i for i in range(21)if b>>i&1]
def mask(Q):return sum(1<<j for j in Q)
def upper(V,need):
    groups=[]
    for b in V:
        for cls in groups:
            if all((q&b).bit_count()>=3 for q in cls):
                cls.append(b);break
        else:groups.append([b])
    if len(groups)<need:return len(groups),1
    v=max(V,key=lambda a:sum((b&a).bit_count()>=3 for b in V))
    left,n=upper([u for u in V if u!=v],need)
    if left>=need:return left,n+1
    right,m=upper([u for u in V if (u&v).bit_count()<=2],need-1)
    return max(left,right+1),n+m+1
def check(l):
    idx,t,y,z,*F=map(int,l.split()[1:])
    assert all(0<b<1<<21 and b.bit_count()==5 for b in F)
    assert len(set(F))==len(F)
    deg=[sum(b>>v&1 for b in F)for v in range(21)]
    assert (deg[20],deg[y],deg[z])==(29,29,28) and len({20,y,z})==3
    T={u for b in F for u in C(bits(b),3)}
    assert len(T)==10*len(F)
    V=sorted(set(range(20))-{y,z})
    valid=[mask(q) for q in C(V,5)if all(p not in T for p in C(q,3))]
    for v in sorted(V,key=lambda j:sum(u>>j&1 for u in valid)+3*deg[j]):
        choices=[b for b in valid if b>>v&1]
        m,n=upper(choices,28-deg[v])
        if m+deg[v]<28:
            print(idx,t,y,z,v,deg[v],len(choices),m,deg[v]+m,n)
            return
    raise AssertionError(('unclosed',idx))
assert __debug__
H=[l for l in open('closed.txt')if l.startswith('open ')]
assert len(H)==6
for l in H:check(l)
