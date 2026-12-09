# Ankerlemma: Zaehl-Identitaeten an zufaelligen 5er-Packungen auf 18 Punkten pruefen.
# Allgemein gilt: Summe_i h_i = 2E und Summe_i e_i = n2 + 3 n3 (E = Zahl der Defizitpaare).
# Mit Summe d = 45 und 96 freien Tripeln (nur beim 72er-Code) folgt daraus 78 + 2(n0 + n3).
import itertools, random
random.seed(1)
P = range(18); fehler = 0
for lauf in range(300):
    B = []
    for q in random.sample(list(itertools.combinations(P, 5)), 4000):
        if all(len(set(q) & set(r)) <= 2 for r in B): B.append(q)
    lam = {p: 0 for p in itertools.combinations(P, 2)}
    for q in B:
        for p in itertools.combinations(q, 2): lam[p] += 1
    d = {p: 5 - lam[p] for p in lam}           # bei Packung ist lam <= 5 (A(17,6,4)=20 -> Grad <= 20; hier nur Bezeichnung)
    gedeckt = {t for q in B for t in itertools.combinations(q, 3)}
    frei = [t for t in itertools.combinations(P, 3) if t not in gedeckt]
    D = lambda a, b: d[(min(a, b), max(a, b))] >= 1
    n = [0, 0, 0, 0]
    for t in frei: n[sum(D(a, b) for a, b in itertools.combinations(t, 2))] += 1
    E = sum(1 for p in d if d[p] >= 1)
    h = {i: sum(1 for j in P if j != i and D(i, j)) for i in P}
    e = {i: sum(1 for t in frei if i in t and all(D(i, j) for j in t if j != i)) for i in P}
    # freie Tripel pro Paar = 16 - 3*lam  -> Summe_k k n_k = Summe ueber Defizitpaare (16 - 3 lam)
    ok = (sum(h.values()) == 2 * E and sum(e.values()) == n[2] + 3 * n[3]
          and sum(k * n[k] for k in range(4)) == sum(16 - 3 * lam[p] for p in d if d[p] >= 1))
    fehler += not ok
print("Zufallspackungen:", 300, "| Fehler in den Zaehl-Identitaeten:", fehler)
# Algebra des Lemmas (symbolisch nachgerechnet):
# S = 2(n2 + 3n3) - 2E,  E = n1 + 2n2 + 3n3 - 135,  n0+n1+n2+n3 = 96
for n0 in range(97):
    for n3 in range(97 - n0):
        for n2 in range(97 - n0 - n3):
            n1 = 96 - n0 - n2 - n3; E = n1 + 2 * n2 + 3 * n3 - 135
            assert 2 * (n2 + 3 * n3) - 2 * E == 78 + 2 * (n0 + n3)
print("Algebra 78 + 2(n0+n3): fuer alle (n0..n3) mit Summe 96 bestaetigt; 78/18 = 4,33 > 4 -> ein Punkt mit Score >= 5")
