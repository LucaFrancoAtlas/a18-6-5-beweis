from collections import Counter
import sys
assert __debug__
def rows(f):return [list(map(int,l.split())) for l in open(f)]
L=rows('../pair/pool21')
assert [t for t,q in enumerate(L)if t>=5 and min(sum(b>>v&1 for b in q) for v in range(20))<5]==[29]
q=L[29]
G=[p for t,*p in rows('../near21/all/aut.txt')if t==24]
assert len(G)==4
for p in G:
   assert sorted(p)==list(range(20))
   assert {sum(1<<p[j]for j in range(20)if b>>j&1)for b in q}==set(q)
expected={min(p[v] for p in G)for v in range(20)if sum(b>>v&1 for b in q)==6}
assert expected=={2,5,9,13,14}
S=rows('stats.txt')
assert [a[1]for a in S]==sorted(expected)
R=rows('rejections.txt')
pos=0;number=0
for t,y,n,k,full,tests,nodes,passed in S:
   assert t==29 and n>=k>0 and full==passed==0
   data=R[pos:pos+k];pos+=k
   assert len(data)==k and len({l[2] for l in data})==k
   assert all(a==t and b==y and 0<=i<n and z==1 and h>0 and 0<=f<19 for a,b,i,z,h,f in data)
   assert sum(l[4]for l in data)==nodes
   number+=n*sum(min(p[v]for p in G)==y for v in range(20))
assert pos==len(R)
print('Type 29 with all partner types, assignments and representatives',number,pos)
