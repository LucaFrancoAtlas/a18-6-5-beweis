# Probe der Zaehlformel an echten Blockfamilien (27 Punkte, 6er-Bloecke, kein Tripel doppelt)
import json, itertools, sys, random
from fractions import Fraction
def check(blocks, name):
    V=27
    lam={}
    cov=set()
    for b in blocks:
        assert len(set(b))==6
        for t in itertools.combinations(sorted(b),3):
            assert t not in cov, "Tripel doppelt"
            cov.add(t)
        for pr in itertools.combinations(sorted(b),2): lam[pr]=lam.get(pr,0)+1
    d={pr:6-lam.get(pr,0) for pr in itertools.combinations(range(V),2)}
    assert min(d.values())>=0
    F=V*(V-1)*(V-2)//6-len(cov); Delta=sum(d.values())
    T=[0,0,0,0]
    for t in itertools.combinations(range(V),3):
        if t in cov: continue
        T[sum(1 for pr in itertools.combinations(t,2) if d[pr]>0)]+=1
    tot=Fraction(0)
    for p in range(V):
        dd=lambda j:d[(min(p,j),max(p,j))]
        full=[j for j in range(V) if j!=p and dd(j)==0]
        a=sum(1 for i,j in itertools.combinations(full,2) if tuple(sorted((p,i,j))) not in cov)
        x=sum(max(0,dd(j)-1) for j in range(V) if j!=p)
        tot+=a-Fraction(x,2)
    rhs=2*F-5*Delta+T[0]+T[3]
    print(f"{name}: Bloecke={len(blocks)} F={F} Delta={Delta} T={T} links={tot} rechts={rhs} {'GLEICH' if tot==rhs else 'VERSCHIEDEN'}")
    return tot==rhs
d=json.load(open(sys.argv[1]))
inv=d['inversive']
ok=check(inv,"130er-Konstruktion")
random.seed(5)
for k in (129,120,100,60):
    ok&=check(random.sample(inv,k),f"Teilfamilie {k}")
# Formelwerte fuer 134
print("fuer 134 Bloecke: F=",2925-134*20,"Delta=",351*6-134*15,"untere Schranke=",2*(2925-134*20)-5*(351*6-134*15))
print("fuer 133 Bloecke: untere Schranke=",2*(2925-133*20)-5*(351*6-133*15),"obere=",1.5*(27*30-133*6))
sys.exit(0 if ok else 1)
