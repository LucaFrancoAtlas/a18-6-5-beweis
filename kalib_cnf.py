import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))  # Pfade relativ zum Repo-Ordner
import json, itertools, subprocess
from ortools.sat.python import cp_model
cls=json.load(open("restgraphen.json")); V=range(1,18)
CAD=os.environ.get("CADICAL", "cadical")
for k in (22, 9, 0):
    L={tuple(sorted(e)) for e in cls[k][1]}
    blocks=[q for q in itertools.combinations(V,4) if all(p not in L for p in itertools.combinations(q,2))]
    var={q:i+1 for i,q in enumerate(blocks)}
    cl=[]
    for e in itertools.combinations(V,2):
        if e in L: continue
        ids=[var[q] for q in blocks if set(e)<=set(q)]; cl.append(ids); cl+= [[-a,-b] for a,b in itertools.combinations(ids,2)]
    open("/tmp/k.cnf","w").write(f"p cnf {len(blocks)} {len(cl)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in cl))
    out=subprocess.run([CAD,"-q","/tmp/k.cnf"],capture_output=True,text=True,timeout=300).stdout
    sat="s SATISFIABLE" in out
    lits=[int(x) for l in out.splitlines() if l.startswith("v") for x in l.split()[1:]]
    chosen=[blocks[x-1] for x in lits if x>0]
    cover={}
    for q in chosen:
        for p in itertools.combinations(q,2): cover[p]=cover.get(p,0)+1
    ok = sat and len(chosen)==20 and all(cover.get(e,0)==(0 if e in L else 1) for e in itertools.combinations(V,2))
    print(f"Typ {k}: CNF-Weg {'SAT' if sat else 'nicht SAT'}, 20 Bloecke und Ueberdeckung direkt geprueft: {ok}")
