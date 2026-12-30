"""Audit coverage and triangle leaves. A replay of generation is separate."""
from finish import reduce,validate,bits,triples
from pathlib import Path
from collections import Counter
import json
if not __debug__:raise SystemExit('Enable Python assertions')
def read(name):return [list(map(int,l.split())) for l in open(name)]
def index(rows,k,refs):
    assert len(rows)==k*275
    d={}
    for n,r in enumerate(rows):
        t,j=divmod(n,k)
        F=[v for v in range(18) if sum((m>>v)&1 for m in refs[t])==5]
        assert len(F)>=16 and r[:3]==[t,j+1,F[j]] and len(r)==(8 if k==6 else 9)
        assert all(m>=0 for m in r) and r[3]>=r[4] and r[5]>=r[6]
        if j:assert all(a>=b for a,b in zip(r[5:8],rows[n-1][5:8]))
        else:assert not any(r[5:])
        d[t,j+1]=r
    return d
def audit(short,long,records,refs):
    a=index(short,6,refs);b=index(long,16,refs)
    for k,r in a.items():assert r[7]==0 and r==b[k][:8]
    N=Counter();seen=set();bounds=[];cert=[]
    for rec in records:
        t,i,j,u,*r=rec
        assert len(r)==66 and 0<=t<275 and 0<=u<i<j and (t,i,j,u) not in seen
        seen.add((t,i,j,u))
        B,C,G=reduce(t,r,refs)
        ends=[];k=0
        for pos in range(1,17):
            k+=b[t,pos][4];ends.append(k)
        assert j<k
        positions=[next(p for p,m in enumerate(ends,1) if m>v) for v in (i,j,u)]
        assert positions[2]<positions[0]<positions[1]
        for pos,off in zip(positions,(0,22,44)):
            assert all((m>>b[t,pos][2])&1 for m in r[off:off+22])
        N[t,positions[1]]+=1
        bounds.append(len(B)+len(G))
        assert bounds[-1]<81
        upper=[sum((b>>v)&1 for b in B)+sum(any(b>>v&1 for b in group) for group in G) for v in range(19)]
        assert sum(d>=22 for d in upper)<=5
        cert.append(dict(degree_upper=upper,type=t,indices=[i,j,u],fixed=sorted(B),additional_candidates=C,conflict_classes=[sorted(g) for g in G],bound=bounds[-1]))
    for t in range(275):
        current=0
        for j in range(1,17):
            current+=N[t,j]
            assert current==b[t,j][7]
    summary={}
    for k in (6,11,16):
        rows=[r for r in long if r[1]<=k]
        summary[k]=[sum(r[j] for r in rows if j in (3,4) or r[1]==k) for j in range(3,8)]
    print('raw / distinct / equal signatures / compatible / triangles',summary)
    print('Triangle maximum bound',max(bounds,default=None))
    return cert,summary
if __name__=='__main__':
    refs=read('../a19/reps.txt');assert len(refs)==275
    d,s=audit(read('short.tsv'),read('long.tsv'),read('triangles.tsv'),refs)
    Path('certificates.json').write_text(json.dumps(d,indent=1)+'\n')
    Path('summary.json').write_text(json.dumps(s,indent=1)+'\n')
    print('OK 19, data audit only')
