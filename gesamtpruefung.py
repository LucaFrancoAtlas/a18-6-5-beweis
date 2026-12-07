import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))  # Pfade relativ zum Repo-Ordner
# Gesamtpruefung der Beweiskette fuer "kein (18,6,5)-Code mit 72 Woertern".
import json, glob
cls = json.load(open("restgraphen.json"))
# Anker-Typen neu bestimmen (Score = 2*Kernkanten im Restgraph - Kerngroesse >= 5)
anker = []
for k, (p, E) in enumerate(cls):
    deg = {}
    for a, b in E: deg[a] = deg.get(a, 0) + 1; deg[b] = deg.get(b, 0) + 1
    H = {v for v in deg if deg[v] > 1}
    e = sum(1 for a, b in E if a in H and b in H)
    if 2 * e - len(H) >= 5: anker.append(k)
z = {json.load(open(f))["typ"]: json.load(open(f)) for f in glob.glob("zert/typ_*.json")}
fehlt = [k for k in anker if k not in z]
ok = [k for k in anker if k in z and z[k]["sterne_gezaehlt"] == z[k]["bahnen_summe"]
      and z[k]["drat_verifiziert"] == z[k]["klassen"] and z[k]["probleme"] == 0]
print("Restgraph-Klassen:", len(cls), "| Anker-Typen:", len(anker))
print("Zertifiziert:", len(ok), "| fehlend:", fehlt, "| fehlerhaft:", [k for k in anker if k in z and k not in ok])
print("Klassen gesamt:", sum(z[k]["klassen"] for k in ok), "| Sterne gesamt:", sum(z[k]["sterne_gezaehlt"] for k in ok))
print("ERGEBNIS:", "ALLE 23 ANKER-TYPEN ZERTIFIZIERT UNMOEGLICH" if len(ok) == len(anker) == 23 else "NOCH OFFEN")
