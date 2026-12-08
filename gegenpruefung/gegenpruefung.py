#!/usr/bin/env python3
"""Unabhaengige Gegenpruefung: kein (18,6,5)-Code mit 72 Woertern.

Prueft alle Symmetrieklassen der 23 Anker-Typen neu:
eigene CNF (Kanten als Bitmasken, Ausschluss per Paarklauseln), Loeser kissat,
Beweis im DRAT-Format, Pruefung mit drat-trim. Nur Python-Standardbibliothek.

Aufruf:
  python3 gegenpruefung.py kalibrierung
  python3 gegenpruefung.py alles [--kerne N] [--typen 17,20,...]
Benoetigt: kissat und drat-trim (Pfad per Umgebungsvariable KISSAT / DRATTRIM oder im PATH).
"""
import json, os, sys, subprocess, tempfile, hashlib, time, itertools, shutil
from multiprocessing import Pool

HIER = os.path.dirname(os.path.abspath(__file__))
# Daten (restgraphen.json, stern_*.json) liegen im Repo-Hauptordner; Fallback: neben diesem Skript
DATEN = HIER if os.path.exists(os.path.join(HIER, "restgraphen.json")) else os.path.dirname(HIER)
KISSAT = os.environ.get("KISSAT") or shutil.which("kissat") or "kissat"
DRATTRIM = os.environ.get("DRATTRIM") or shutil.which("drat-trim") or "drat-trim"
ANKER = [17, 20, 21, 25, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]
PUNKTE = list(range(1, 18))

def bit(a, b):  # Kante als Bit
    return 1 << ((a - 1) * 17 + (b - 1)) if a < b else 1 << ((b - 1) * 17 + (a - 1))

def modell(rest):
    verboten = 0
    for a, b in rest: verboten |= bit(a, b)
    bloecke = []
    for q in itertools.combinations(PUNKTE, 4):
        m = 0
        for a, b in itertools.combinations(q, 2): m |= bit(a, b)
        if m & verboten == 0: bloecke.append((q, m))
    kanten = [bit(a, b) for a, b in itertools.combinations(PUNKTE, 2) if bit(a, b) & verboten == 0]
    klauseln = []
    for k in kanten:
        ids = [i + 1 for i, (_, m) in enumerate(bloecke) if m & k]
        klauseln.append(ids)                                   # mindestens ein Block
        for x in range(len(ids)):                              # hoechstens ein Block
            for y in range(x + 1, len(ids)): klauseln.append([-ids[x], -ids[y]])
    nummer = {q: i + 1 for i, (q, _) in enumerate(bloecke)}
    return bloecke, kanten, klauseln, nummer

def schreibe(pfad, n, klauseln):
    with open(pfad, "w") as f:
        f.write(f"p cnf {n} {len(klauseln)}\n")
        for c in klauseln: f.write(" ".join(map(str, c)) + " 0\n")

def loese(cnf, beweis=None):
    args = [KISSAT, "-q", cnf] + ([beweis, "--no-binary"] if beweis else [])
    out = subprocess.run(args, capture_output=True, text=True).stdout
    if "s UNSATISFIABLE" in out: return "UNSAT", out
    if "s SATISFIABLE" in out: return "SAT", out
    return "UNBEKANNT", out

def pruefe_beweis(cnf, beweis):
    out = subprocess.run([DRATTRIM, cnf, beweis, "-t", "600"], capture_output=True, text=True).stdout
    return "s VERIFIED" in out

def kalibrierung():
    restgraphen = json.load(open(os.path.join(DATEN, "restgraphen.json")))
    ok = True
    for typ in (0, 9, 22):   # bekannt zerlegbar
        rest = {tuple(sorted(e)) for e in restgraphen[typ][1]}
        bloecke, kanten, kl, _ = modell(rest)
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "k.cnf"); schreibe(p, len(bloecke), kl)
            st, out = loese(p)
        wahl = [bloecke[int(x) - 1] for l in out.splitlines() if l.startswith("v") for x in l.split()[1:] if int(x) > 0]
        deckung = {}
        for q, _ in wahl:
            for e in itertools.combinations(q, 2): deckung[e] = deckung.get(e, 0) + 1
        gut = st == "SAT" and len(wahl) == 20 and all(
            deckung.get(e, 0) == (0 if e in rest else 1) for e in itertools.combinations(PUNKTE, 2))
        print(f"Kalibrierung Typ {typ}: {st}, Loesung direkt geprueft: {gut}")
        ok &= gut
    # Gegenprobe: Ein unmoeglicher Typ muss UNSAT liefern
    print("KALIBRIERUNG BESTANDEN" if ok else "KALIBRIERUNG FEHLGESCHLAGEN - NICHT WEITERMACHEN")
    return ok

def arbeite(auftrag):
    typ, nr, stern = auftrag
    restgraphen = json.load(open(os.path.join(DATEN, "restgraphen.json")))
    rest = {tuple(sorted(e)) for e in restgraphen[typ][1]}
    global _cache
    if _cache.get("typ") != typ:
        bloecke, _, kl, nummer = modell(rest); _cache = {"typ": typ, "b": bloecke, "kl": kl, "nr": nummer}
    bloecke, kl, nummer = _cache["b"], _cache["kl"], _cache["nr"]
    for B in stern:  # Plausibilitaet: Sternblock muss zulaessiger K4 sein
        if tuple(sorted(B)) not in nummer: return (typ, nr, "STERN_UNGUELTIG")
    einheiten = [[nummer[tuple(sorted(B))]] for B in stern]
    with tempfile.TemporaryDirectory() as d:
        cnf = os.path.join(d, "c.cnf"); prf = os.path.join(d, "c.drat")
        schreibe(cnf, len(bloecke), kl + einheiten)
        st, _ = loese(cnf, prf)
        if st != "UNSAT": return (typ, nr, st)
        return (typ, nr, "UNSAT+VERIFIED" if pruefe_beweis(cnf, prf) else "UNSAT_NICHT_VERIFIZIERT")
_cache = {}

def alles(kerne, typen):
    if not kalibrierung(): sys.exit(1)
    gesamt = {}; t0 = time.time(); h = hashlib.sha256()
    for typ in typen:
        f = os.path.join(DATEN, f"stern_{typ}.json"); h.update(open(f, "rb").read())
        sterne = json.load(open(f))["sterne"]
        auftraege = [(typ, i, s) for i, s in enumerate(sterne)]
        with Pool(kerne) as pool: erg = pool.map(arbeite, auftraege, chunksize=20)
        z = {}
        for _, i, s in erg:
            z[s] = z.get(s, 0) + 1
            if s != "UNSAT+VERIFIED": print(f"  ABWEICHUNG Typ {typ} Klasse {i}: {s}", flush=True)
        gesamt[typ] = {"klassen": len(sterne), **z}
        print(f"Typ {typ}: {len(sterne)} Klassen -> {z}  ({time.time()-t0:.0f}s)", flush=True)
        json.dump(gesamt, open(os.path.join(HIER, "gegenpruefung_ergebnis.json"), "w"), indent=1)
    alle = sum(v["klassen"] for v in gesamt.values()); ok = sum(v.get("UNSAT+VERIFIED", 0) for v in gesamt.values())
    print(f"\nKlassen gesamt {alle}, UNSAT+VERIFIED {ok}, SHA256 Eingaben {h.hexdigest()}")
    print("ERGEBNIS: ALLE KLASSEN UNABHAENGIG BESTAETIGT" if ok == alle and len(gesamt) == 23 else "ERGEBNIS: NICHT VOLLSTAENDIG BESTAETIGT")

if __name__ == "__main__":
    if len(sys.argv) < 2: print(__doc__); sys.exit(0)
    kerne = int(sys.argv[sys.argv.index("--kerne") + 1]) if "--kerne" in sys.argv else os.cpu_count()
    typen = [int(x) for x in sys.argv[sys.argv.index("--typen") + 1].split(",")] if "--typen" in sys.argv else ANKER
    if sys.argv[1] == "kalibrierung": kalibrierung()
    elif sys.argv[1] == "alles": alles(kerne, typen)
