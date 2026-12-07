import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))  # Pfade relativ zum Repo-Ordner
# Stufe: Stern eines Grad-1-Punktes u0 festlegen, bis auf Symmetrie (nauty), dann jeden Fall loesen.
import itertools, json, sys, time
from pynauty import Graph, certificate, autgrp
from ortools.sat.python import cp_model
cls = json.load(open("restgraphen.json"))
k = int(sys.argv[1]); T = float(sys.argv[2]); MAXC = int(sys.argv[3])
V = list(range(1, 18))
L = {tuple(sorted(e)) for e in cls[k][1]}
inG = lambda a, b: (min(a, b), max(a, b)) not in L
deg = {v: sum(v in e for e in L) for v in V}
def canon_L_plus(blocks):
    n = 17 + len(blocks); adj = {i: [] for i in range(n)}
    for a, b in L: adj[a-1].append(b-1)
    for j, B in enumerate(blocks):
        for v in B: adj[17+j].append(v-1)
    g = Graph(n, adjacency_dict=adj, vertex_coloring=[set(range(17)), set(range(17, n))] if blocks else [set(range(17))])
    return certificate(g)
# u0: Grad-1-Punkt mit moeglichst kleinem Stabilisator -> einfach den ersten waehlen, aber Bahnen von u0 beachten
U = [v for v in V if deg[v] == 1]
best = None
for u0 in U:
    nb = [v for v in V if v != u0 and inG(u0, v)]
    stars = []
    def rec(rest, cur):
        if len(stars) > 400000: return
        if not rest: stars.append(list(cur)); return
        a = rest[0]
        for b, c in itertools.combinations(rest[1:], 2):
            if inG(a, b) and inG(a, c) and inG(b, c):
                cur.append((u0, a, b, c)); rec([x for x in rest if x not in (a, b, c)], cur); cur.pop()
    rec(nb, [])
    seen = {}
    for st in stars:
        c = canon_L_plus(st)
        seen.setdefault(c, st)
    print(f"Typ {k}: u0={u0}: {len(stars)} Sterne, {len(seen)} Klassen", flush=True)
    if best is None or len(seen) < len(best[1]): best = (u0, list(seen.values()))
    break
u0, reps = best
Q = [q for q in itertools.combinations(V, 4) if all(inG(*p) for p in itertools.combinations(q, 2))]
r = {v: (16 - deg[v]) // 3 for v in V}
from collections import Counter
cnt = Counter(); t0 = time.time()
for i, st in enumerate(reps[:MAXC]):
    m = cp_model.CpModel(); y = {q: m.NewBoolVar('') for q in Q}
    for e in itertools.combinations(V, 2):
        if e not in L: m.AddExactlyOne([y[q] for q in Q if set(e) <= set(q)])
    for v in V: m.Add(sum(y[q] for q in Q if v in q) == r[v])
    for B in st: m.Add(y[tuple(sorted(B))] == 1)
    s = cp_model.CpSolver(); s.parameters.num_workers = 2; s.parameters.max_time_in_seconds = T
    stt = s.StatusName(s.Solve(m)); cnt[stt] += 1
    if stt in ("OPTIMAL", "FEASIBLE"):
        print("ZERLEGUNG GEFUNDEN in Klasse", i, flush=True); break
print(f"Typ {k}: {dict(cnt)} von {min(len(reps),MAXC)} Klassen in {time.time()-t0:.0f}s", flush=True)
json.dump({"typ":k,"u0":u0,"klassen":len(reps),"ergebnis":dict(cnt),"sterne":reps},open(f"stern_{k}.json","w"))
