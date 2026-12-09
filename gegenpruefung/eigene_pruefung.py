# Unabhaengige Pruefung A(18,6,5) <= 71 (eigener Code, kein pynauty, kein Repo-Code).
# Aufruf: python3 eigene_pruefung.py <repo-ordner> <teil>   teil = graphen | sterne | sat
import sys, os, json, itertools, random, subprocess, time
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

REPO = sys.argv[1]; TEIL = sys.argv[2]
KISSAT = os.environ.get("KISSAT", "kissat"); DRAT = os.environ.get("DRATTRIM", "drat-trim")
V = list(range(1, 18))
repo = json.load(open(os.path.join(REPO, "restgraphen.json")))

def score(E):
    deg = {}
    for a, b in E: deg[a] = deg.get(a, 0) + 1; deg[b] = deg.get(b, 0) + 1
    H = {v for v in deg if deg[v] > 1}
    return 2 * sum(1 for a, b in E if a in H and b in H) - len(H)

def graph(E):
    g = nx.Graph(); g.add_nodes_from(V); g.add_edges_from(E); return g

# ---------- Teil 1: alle Restgraphen selbst aufzaehlen (anderer Weg: Gradfolge -> Kanten-Backtracking) ----------
def eigene_restgraphen():
    # Grad 1+3d, Summe d = 5, 17 Ecken, 16 Kanten. Ecken mit d>0 = Kern (hoechstens 5).
    found = []
    for k in range(1, 6):
        for ds in itertools.combinations_with_replacement(range(1, 6), k):
            if sum(ds) != 5: continue
            deg = [1 + 3 * d for d in ds] + [1] * (17 - k)
            # alle Graphen mit dieser Gradfolge per Backtracking ueber Kanten in fester Reihenfolge
            res = []
            def bt(i, rest, edges):
                if i == 17:
                    if all(r == 0 for r in rest): res.append(list(edges))
                    return
                if rest[i] == 0: bt(i + 1, rest, edges); return
                # Ecke i braucht noch rest[i] Partner j > i; Grad-1-Ecken nur kanonisch (kleinster freier)
                cand = [j for j in range(i + 1, 17) if rest[j] > 0]
                core_c = [j for j in cand if j < k]; leaf_c = [j for j in cand if j >= k]
                for m in range(0, min(rest[i], len(core_c)) + 1):
                    for cc in itertools.combinations(core_c, m):
                        need = rest[i] - m
                        if need > len(leaf_c): continue
                        pick = leaf_c[:need]  # Blaetter sind austauschbar
                        for j in cc + tuple(pick): rest[j] -= 1
                        rest[i] = 0
                        bt(i + 1, rest, edges + [(i + 1, j + 1) for j in cc + tuple(pick)])
                        rest[i] = m + need
                        for j in cc + tuple(pick): rest[j] += 1
            bt(0, deg[:], [])
            found += res
    klassen = []
    for E in found:
        g = graph(E)
        if not any(nx.is_isomorphic(g, h) for _, h in klassen): klassen.append((E, g))
    return klassen

if TEIL == "graphen":
    t = time.time(); mine = eigene_restgraphen()
    print("Eigene Aufzaehlung: Restgraph-Klassen =", len(mine))
    repo_g = [graph([tuple(e) for e in E]) for _, E in repo]
    match = {}
    for i, (E, g) in enumerate(mine):
        js = [j for j, h in enumerate(repo_g) if nx.is_isomorphic(g, h)]
        assert len(js) == 1, (i, js); match[i] = js[0]
    print("Jede eigene Klasse genau einer Repo-Klasse zugeordnet:", sorted(match.values()) == list(range(48)))
    anker_mine = sorted(match[i] for i, (E, g) in enumerate(mine) if score(E) >= 5)
    anker_repo = sorted(k for k, (_, E) in enumerate(repo) if score([tuple(e) for e in E]) >= 5)
    print("Anker-Typen (Score>=5), eigene Rechnung:", len(anker_mine), anker_mine)
    print("Uebereinstimmung mit Repo-Bestimmung:", anker_mine == anker_repo)
    json.dump(anker_mine, open("anker.json", "w")); print(f"{time.time()-t:.0f}s")

# ---------- Teil 2: Sterne selbst zaehlen, Symmetrie-Reduktion selbst pruefen ----------
def setup(k):
    L = {tuple(sorted(e)) for e in repo[k][1]}
    ok = lambda a, b: (min(a, b), max(a, b)) not in L
    return L, ok

def alle_sterne(u0, ok):
    nb = [v for v in V if v != u0 and ok(u0, v)]
    out = []
    def rec(rest, cur):
        if not rest: out.append(frozenset(cur)); return
        a = min(rest)
        for b, c in itertools.combinations(sorted(rest - {a}), 2):
            if ok(a, b) and ok(a, c) and ok(b, c): rec(rest - {a, b, c}, cur + [frozenset((a, b, c))])
    rec(set(nb), []); return out

if TEIL == "sterne":
    anker = json.load(open("anker.json")); gesamt_s = gesamt_k = 0; alles_ok = True
    for k in anker:
        t = time.time(); L, ok = setup(k)
        d = json.load(open(os.path.join(REPO, f"stern_{k}.json"))); u0 = d["u0"]
        reps = [frozenset(frozenset(x for x in B if x != u0) for B in st) for st in d["sterne"]]
        g = graph(L); g.nodes[u0]["c"] = 1
        for v in V:
            if v != u0: g.nodes[v]["c"] = 0
        G = [m for m in GraphMatcher(g, g, node_match=lambda x, y: x["c"] == y["c"]).isomorphisms_iter()]
        sterne = alle_sterne(u0, ok)
        img = lambda s, m: frozenset(frozenset(m[x] for x in T) for T in s)
        canon = lambda s: min(tuple(sorted(tuple(sorted(T)) for T in img(s, m))) for m in G)
        gueltig = all(len(s) == 5 and all(ok(a, b) for T in s for a, b in itertools.combinations(list(T) + [u0], 2)) for s in reps)
        cans = [canon(s) for s in reps]
        verschieden = len(set(cans)) == len(cans)
        bahnsumme = sum(len(G) // sum(1 for m in G if img(s, m) == s) for s in reps)
        r = gueltig and verschieden and bahnsumme == len(sterne)
        alles_ok &= r; gesamt_s += len(sterne); gesamt_k += len(reps)
        print(f"Typ {k}: |Stab(u0)|={len(G)} Sterne(eigen)={len(sterne)} Bahnsumme={bahnsumme} Klassen={len(reps)} "
              f"gueltig={gueltig} paarweise_verschieden={verschieden} -> {'OK' if r else 'FEHLER'} ({time.time()-t:.0f}s)", flush=True)
    print("STERNE GESAMT", gesamt_s, "KLASSEN GESAMT", gesamt_k, "ALLES OK" if alles_ok else "FEHLER")

# ---------- Teil 3: eigene CNF, kissat + drat-trim ----------
def cnf_basis(L, ok):
    Q = [q for q in itertools.combinations(V, 4) if all(ok(a, b) for a, b in itertools.combinations(q, 2))]
    var = {q: i + 1 for i, q in enumerate(Q)}
    cl = []
    for e in itertools.combinations(V, 2):          # jede Kante ausserhalb L mindestens einmal
        if e not in L: cl.append([var[q] for q in Q if e[0] in q and e[1] in q])
    for q, r in itertools.combinations(Q, 2):        # zwei Bloecke mit gemeinsamer Kante nie zusammen
        if len(set(q) & set(r)) >= 2: cl.append([-var[q], -var[r]])
    return Q, var, cl

def loese(Q, var, cl, units, name):
    cnf, prf = f"/tmp/{name}.cnf", f"/tmp/{name}.drat"
    alle = cl + [[u] for u in units]
    with open(cnf, "w") as f:
        f.write(f"p cnf {len(Q)} {len(alle)}\n")
        for c in alle: f.write(" ".join(map(str, c)) + " 0\n")
    o = subprocess.run([KISSAT, "-q", "--no-binary", cnf, prf], capture_output=True, text=True).stdout
    if "s UNSATISFIABLE" in o:
        v = subprocess.run([DRAT, cnf, prf, "-t", "600"], capture_output=True, text=True).stdout
        os.remove(prf); return "UNSAT_VERIFIED" if "s VERIFIED" in v else "UNSAT_NICHT_VERIFIZIERT"
    if "s SATISFIABLE" in o:
        lits = {int(x) for line in o.splitlines() if line.startswith("v") for x in line.split()[1:]}
        bl = [q for q in Q if var[q] in lits]
        cov = [p for q in bl for p in itertools.combinations(q, 2)]
        echt = len(bl) == 20 and len(cov) == len(set(cov)) == 120
        return "SAT_GEPRUEFT" if echt else "SAT_FALSCH"
    return "UNBEKANNT"

if TEIL == "sat":
    anker = json.load(open("anker.json")); n_pro_typ = int(sys.argv[3]); voll = [int(x) for x in sys.argv[4].split(",")] if len(sys.argv) > 4 else []
    random.seed(20261209); bilanz = {}
    for k in [0, 9, 22]:   # Kalibrierung: bekannt zerlegbare Typen muessen SAT liefern
        L, ok = setup(k); Q, var, cl = cnf_basis(L, ok)
        print(f"Kalibrierung Typ {k}:", loese(Q, var, cl, [], f"kal{k}"), flush=True)
    for k in anker:
        t = time.time(); L, ok = setup(k); Q, var, cl = cnf_basis(L, ok)
        st = json.load(open(os.path.join(REPO, f"stern_{k}.json")))["sterne"]
        idx = list(range(len(st))) if k in voll or len(st) <= n_pro_typ else sorted(random.sample(range(len(st)), n_pro_typ))
        res = {}
        for i in idx:
            r = loese(Q, var, cl, [var[tuple(sorted(B))] for B in st[i]], f"t{k}")
            res[r] = res.get(r, 0) + 1
            open(f"klassen_{k}.txt", "a").write(f"{k} {i} {r}\n")
        bilanz[k] = (len(idx), len(st), res)
        print(f"Typ {k}: {len(idx)}/{len(st)} Klassen geprueft -> {res} ({time.time()-t:.0f}s)", flush=True)
    n = sum(v[0] for v in bilanz.values()); okn = sum(v[2].get("UNSAT_VERIFIED", 0) for v in bilanz.values())
    print(f"SAT-TEIL: {okn} von {n} gepruefte Klassen UNSAT + DRAT verifiziert", "ALLES OK" if okn == n else "ABWEICHUNG")
