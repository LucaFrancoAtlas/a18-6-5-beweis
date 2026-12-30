"""Reconcile the 21-point search and every generated edge."""
from collections import Counter
from pathlib import Path
from itertools import combinations
from bisect import bisect_right
if not __debug__:raise SystemExit("assertions required")
def read(name):return [list(map(int,l.split())) for l in open(name)]
rows=read('rows.txt')
L=read('../pair/pool21')
assert len(rows)==71*20 and len(L)==71
seats=[];ends=[]
for t,B in enumerate(L):
    d=[sum(b>>p&1 for b in B) for p in range(20)]
    assert min(d)>=4 and max(d)==6 and sum(d)==4*(30 if t<5 else 29)
    Y=sorted(range(20),key=lambda p:d[p]!=6)
    seats.append(Y)
    offsets=[];eq,ok=0,0
    for h,v in enumerate(rows[t*20:t*20+20]):
        assert v[:3]==[t,h+1,Y[h]] and v[3]>=v[4]>=0 and v[5]>=eq and v[6]>=ok and v[5]>=v[6] and v[7]==0
        offsets.append((offsets[-1] if offsets else 0)+v[4])
        eq,ok=v[5:7]
    ends.append(offsets)
for tr,expect in [(range(5),[1904224,789540,869486,7840]),(range(5,71),[10622492,6716408,4705765,2907])]:
    totals=[sum(v[k] for v in rows if v[0] in tr and (k<5 or v[1]==20)) for k in range(3,7)]
    assert totals==expect
    print('raw / labeled / signatures / compatible',totals)
C=Path('control.txt').read_text().splitlines()
S=read('sum.txt')
edges=Path('edges.txt').read_text().splitlines()
assert len(C)==len(S)==len(edges)==10747
E=set();freq=Counter();seen={};mx=[0,0]
for k,l in enumerate(edges):
    label,*nums=l.split(); assert label=='edge'
    t,i,j,*B=map(int,nums)
    assert 0<=t<71 and 0<=i<j<ends[t][-1] and len(B)==60
    assert (t,i,j) not in E
    E.add((t,i,j))
    a,b=[bisect_right(ends[t],p) for p in (i,j)]
    assert a<b
    freq[t,b]+=1
    for pos,u in [(0,i),(30,j)]:
        Q=B[pos:pos+30]
        assert Q==seen.setdefault((t,u),Q)
        assert Q==sorted(Q) and len(set(Q))==30
        if t>=5:assert Q[0]==0
    c=C[k].split();s=S[k]
    assert list(map(int,c[:6]))==[k+1,t,i,j,seats[t][a],seats[t][b]]
    assert s[:3]==[t,i,j] and s[3]==int(c[6]) and s[-1]<590
    assert c[8]=='18' and c[-2:]==['local','excluded']
    mx[t>=5]=max(mx[t>=5],int(c[9]))
for t in range(71):
    total=0
    for h in range(20):
        total+=freq[t,h]
        assert total==rows[t*20+h][6]
assert mx==[527,531]
print('21: all edges reconciled. Degree sums at most',mx)
