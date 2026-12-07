# Vollzertifizierung: (a) Bahnen-Check der Symmetrie-Reduktion, (b) jede Klasse CaDiCaL + DRAT + drat-trim.
import json, sys, itertools, subprocess, time, os, hashlib
from pynauty import Graph, autgrp
cls = json.load(open("/home/claude/mine/restgraphen.json"))
CAD = "/home/claude/tools/cadical/build/cadical"; DT = "/home/claude/tools/drat-trim/drat-trim"
V = range(1, 18); os.makedirs("/home/claude/mine/zert", exist_ok=True)
tag = sys.argv[2]
def grp(L, blocks):
    n = 17 + len(blocks); adj = {i: [] for i in range(n)}
    for a, b in L: adj[a-1].append(b-1)
    for j, B in enumerate(blocks):
        for v in B: adj[17+j].append(v-1)
    col = [set(range(17)), set(range(17, n))] if blocks else [set(range(17))]
    g = autgrp(Graph(n, adjacency_dict=adj, vertex_coloring=col))
    return round(g[1] * 10 ** g[2])
for k in [int(a) for a in sys.argv[1].split(",")]:
    d = json.load(open(f"/home/claude/mine/stern_{k}.json")); u0 = d["u0"]; reps = d["sterne"]
    L = {tuple(sorted(e)) for e in cls[k][1]}
    # (a) Bahnen: |Stab_Aut(L)(u0)| / |Aut(L + Stern)| summiert = Anzahl Sterne
    # Stabilisator von u0: Aut(L) mit u0 als eigener Farbklasse
    n = 17; adj = {i: [] for i in range(n)}
    for a, b in L: adj[a-1].append(b-1)
    g0 = autgrp(Graph(n, adjacency_dict=adj, vertex_coloring=[{u0-1}, set(range(17)) - {u0-1}]))
    stab = round(g0[1] * 10 ** g0[2])
    orbit_sum = sum(stab // grp(L, st) for st in reps)
    nb = [v for v in V if v != u0 and (min(u0, v), max(u0, v)) not in L]
    inG = lambda a, b: (min(a, b), max(a, b)) not in L
    cnt = [0]
    def rec(rest):
        if not rest: cnt[0] += 1; return
        a = rest[0]
        for b, c in itertools.combinations(rest[1:], 2):
            if inG(a, b) and inG(a, c) and inG(b, c): rec([x for x in rest if x not in (a, b, c)])
    rec(nb)
    # (b) DRAT pro Klasse
    blocks = [q for q in itertools.combinations(V, 4) if all(p not in L for p in itertools.combinations(q, 2))]
    var = {q: i + 1 for i, q in enumerate(blocks)}
    base = []
    for e in itertools.combinations(V, 2):
        if e in L: continue
        ids = [var[q] for q in blocks if set(e) <= set(q)]
        base.append(ids); base += [[-a, -b] for a, b in itertools.combinations(ids, 2)]
    ok = bad = 0; t0 = time.time(); h = hashlib.sha256()
    for i, st in enumerate(reps):
        cnf = f"/home/claude/mine/zert/{tag}.cnf"; prf = f"/home/claude/mine/zert/{tag}.drat"
        cl = base + [[var[tuple(sorted(B))]] for B in st]
        with open(cnf, "w") as f:
            f.write(f"p cnf {len(blocks)} {len(cl)}\n")
            for c in cl: f.write(" ".join(map(str, c)) + " 0\n")
        r = subprocess.run([CAD, "-q", cnf, prf], capture_output=True, text=True).stdout
        if "s UNSATISFIABLE" in r:
            o = subprocess.run([DT, cnf, prf, "-t", "300"], capture_output=True, text=True).stdout
            if "s VERIFIED" in o: ok += 1; h.update(open(prf, "rb").read()[:4096]); continue
        bad += 1; print(f"  PROBLEM Typ {k} Klasse {i}: {r.strip()[-60:]}", flush=True)
    rec_ = {"typ": k, "u0": u0, "sterne_gezaehlt": cnt[0], "bahnen_summe": orbit_sum, "stabilisator": stab,
            "klassen": len(reps), "drat_verifiziert": ok, "probleme": bad, "sek": round(time.time() - t0)}
    json.dump(rec_, open(f"/home/claude/mine/zert/typ_{k}.json", "w"))
    print(f"Typ {k}: Sterne {cnt[0]} = Bahnensumme {orbit_sum}? {cnt[0]==orbit_sum} | Klassen {len(reps)} | DRAT ok {ok} | Probleme {bad} | {rec_['sek']}s", flush=True)
