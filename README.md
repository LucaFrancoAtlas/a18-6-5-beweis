# A(18,6,5) <= 71 — computer-assisted proof (English summary)

There is no binary constant weight code with length 18, minimum distance 6, weight 5 and 72 codewords. Hence A(18,6,5) <= 71 (previously 69 <= A(18,6,5) <= 72, Brouwer's table).

1. A(17,6,4) = 20 forces every point of a 72-word code to lie in exactly 20 codewords; each derived code is a maximum packing of pairs by quadruples on 17 points with a 16-edge leave (degrees 1+3d, sum of d = 5). Up to isomorphism: 48 leave graphs.
2. With deficits d_ij = 5 - lambda_ij (sum 45) and the 96 uncovered triples: sum_i (2e_i - h_i) = 78 + 2(n_0 + n_3) >= 78, so some point has 2e - h >= 5. Only 23 of the 48 leave types qualify.
3. For each of the 23 types, all 4,726,816 stars of a degree-1 vertex (its 5 blocks) were reduced modulo Aut(leave) to 39,176 classes (orbit sums checked exactly). For every class the remaining K4-decomposition of K17 - L is infeasible: CaDiCaL + DRAT, verified by drat-trim; also CP-SAT.
4. Independent re-check: different encoding and solver (kissat + drat-trim), 39,176/39,176 verified; independent recount of leave graphs and symmetry reduction. The original re-check log is not yet available in this repository and will be supplied later. The K5-leave case also follows from the nonexistence of NKTS(12).

Status (07.12.2026): computationally certified and independently re-run; not peer reviewed; no formal (Lean) proof. Computations orchestrated and verified with the ATLAS verification framework. Details (German) below. The dated SHA-256 fingerprint of the original archive is published in github.com/LucaFrancoAtlas/a18-6-5-fingerabdruck; this repository contains the same data and scripts (comments cleaned).

---

# Rechnergestützter Beweis: A(18,6,5) ≤ 71 (kein Code mit 72 Wörtern)

Stand: 07.12.2026. Status: rechnerisch vollständig zertifiziert und unabhängig nachgerechnet; nicht begutachtet (kein Peer-Review), kein Lean-Beweis.

Bisher (Brouwer-Tabelle, abgerufen 06.12.2026): 69 ≤ A(18,6,5) ≤ 72.

## Beweiskette

Herkunft jeder Stufe: [bekannt] = Literatur, [abgeleitet] = von Hand hergeleitet, [gerechnet] = Rechnung mit Zertifikat.

1. **[bekannt]** A(17,6,4) = D(17,4,2) = 20 (Brouwer). Daher liegt jeder Punkt eines (18,6,5)-Codes in höchstens 20 Wörtern.
2. **[abgeleitet]** Ein Code mit 72 Wörtern hat 5·72 = 360 = 18·20 Punktinzidenzen, also liegt jeder Punkt in genau 20 Wörtern.
3. **[abgeleitet]** Die Wörter durch einen Punkt p bilden eine Paarpackung mit 20 Viererblöcken auf 17 Punkten. Ihr Restgraph (nicht überdeckte Paare) hat 16 Kanten. Jeder Punkt hat dort den Grad 1 + 3d mit d ≥ 0 und Σd = 5.
4. **[gerechnet, zweifach]** Bis auf Isomorphie gibt es genau 48 solche Restgraphen (zwei unabhängige Aufzählungen: nauty-Kanonform und NetworkX-Graphenkatalog).
5. **[abgeleitet]** Ankerlemma: Mit d_ij = 5 − λ_ij (Σ = 45), 96 nicht überdeckten Tripeln und n_k = Zahl der freien Tripel mit k Defizitkanten gilt Σ_i (2e_i − h_i) = 78 + 2(n_0 + n_3) ≥ 78 > 18·4. Also gibt es einen Punkt mit 2e − h ≥ 5. Nur 23 der 48 Restgraphen erfüllen das. OBdA ist dieser Punkt p.
6. **[abgeleitet]** Jeder Punkt u0 mit Restgraph-Grad 1 liegt in genau 5 Blöcken der Packung. Diese bilden einen „Stern“, der seine 15 Nachbarn in 5 Dreiergruppen teilt.
7. **[gerechnet]** Für jeden der 23 Anker-Typen werden alle Sterne von u0 aufgezählt (insgesamt 4.726.816), dann bis auf Automorphismen des Restgraphen reduziert (39.176 Klassen). Kontrolle mit dem Bahnensatz: Σ |Stab(u0)| / |Aut(Restgraph + Stern)| = Anzahl der Sterne, exakt erfüllt bei allen 23 Typen.
8. **[gerechnet, zweifach]** Jede der 39.176 Klassen: Die Zerlegung des Rests in Viererblöcke ist unmöglich.
   - Weg A: CP-SAT, alle Klassen INFEASIBLE.
   - Weg B: eigene direkte CNF (eine Variable pro zulässigem K4, je Kante „genau eins“), Stern als Einheitsklauseln, CaDiCaL → DRAT-Beweis → drat-trim: alle 39.176 „s VERIFIED“.
9. Daraus folgt: Kein Anker-Typ ist als Packung realisierbar, also gibt es keinen Code mit 72 Wörtern, also A(18,6,5) ≤ 71.

## Kontrollen (Kalibrierung)

- Bei den bekannt zerlegbaren Typen 0, 9 und 22 findet die Pipeline sofort eine Zerlegung, und zwar über beide Wege (CP-SAT und CNF/CaDiCaL). Die Lösungen sind direkt geprüft: 20 Blöcke, jedes Paar außerhalb des Restgraphen genau einmal überdeckt.
- Typ 47 ist zusätzlich mathematisch ausgeschlossen: Er würde 5 kantenfremde Dreiecksfaktoren auf 12 Punkten verlangen, und NKTS(12) existiert nicht.

## Unabhängige Gegenprüfung (07.12.2026)

- Zweite Kodierung (Kanten als Bitmasken) und anderer Löser (kissat statt CaDiCaL), jede Klasse mit DRAT-Beweis und drat-trim; ausgeführt in einer getrennten Sitzung ohne Zugriff auf diese Rechnung. Ergebnis: 39.176 / 39.176 Klassen UNSAT+VERIFIED, keine Abweichung, Kalibrierung bestanden (Ordner `gegenpruefung/`).
- Zusätzlich eine externe Prüfung mit eigener Aufzählung: Ankerlemma, 48 Restgraphen, 23 Anker-Typen, Vollständigkeit der Symmetriereduktion (alle 4.726.816 Sterne rekonstruiert) und 200 Stichproben mit Z3 bestanden.

Das Original-Ergebnisprotokoll der unabhängigen Gegenprüfung (39.176 / 39.176 UNSAT+VERIFIED mit kissat + drat-trim) liegt hier noch nicht vor und wird nachgereicht.

## Grenzen

- Nicht begutachtet. Rechnungen und Gegenprüfungen wurden mit dem ATLAS-Verifikationsframework gesteuert und geprüft; eine Prüfung durch Fachleute steht aus.
- Die DRAT-Beweise belegen nur die Unerfüllbarkeit genau dieser CNF-Dateien. Dass die CNF das Problem korrekt abbildet, belegen die Kalibrierung und Weg A.
- Kein Lean-Beweis.
- Ob 71 oder 70 möglich sind, ist offen. Die untere Schranke bleibt 69.

## Dateien

`restgraph.py`, `restgraphen.json` (Stufe 4), `stern.py` (Stufe 7 und Weg A), `zertifiziere_alle.py` (Stufe 7, Bahnensatz, Weg B), `zert/typ_*.json` (Ergebnisse je Typ), `gesamtpruefung.py` (prüft die ganze Kette), `kalib_cnf.py` (Kalibrierung), `sterne.log`, `zert*.log`.
Voraussetzungen: `pip install -r requirements.txt`; für die komplette Neuberechnung zusätzlich cadical und drat-trim (Pfade über die Umgebungsvariablen `CADICAL` / `DRAT_TRIM`, sonst aus dem PATH). Alle Skripte arbeiten relativ zum Repo-Ordner. Nachrechnen: `python3 gesamtpruefung.py`. Komplett neu rechnen: `python3 zertifiziere_alle.py <Typen> X` (etwa 3,5 CPU-Stunden; benötigt cadical und drat-trim).
