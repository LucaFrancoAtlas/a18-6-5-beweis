# Unabhängige Prüfung: A(18,6,5) ≤ 71

Datum: 09.12.2026
Geprüft: github.com/LucaFrancoAtlas/a18-6-5-beweis, Stand a1a84bc
Prüfweg: eigener Code (networkx, kissat, drat-trim). Kein Repo-Code wiederverwendet, kein pynauty, kein CaDiCaL, kein CP-SAT.

## Ergebnis

Kein Fehler gefunden. Jede gerechnete Stufe ist hier eigenständig und vollständig nachgerechnet.

| Stufe | Inhalt | Herkunft | Ergebnis heute |
|---|---|---|---|
| 1 | A(17,6,4) = 20 | bekannt (Brouwer-Tabelle) | übernommen, nicht neu geprüft |
| 2–3 | jeder Punkt in genau 20 Wörtern; Restgraph 16 Kanten, Grad 1+3d, Σd = 5 | abgeleitet | von Hand nachgerechnet: bestanden |
| 4 | genau 48 Restgraphen | gerechnet | eigene Aufzählung (anderer Algorithmus): 48, jede genau einer Repo-Klasse zugeordnet: bestanden |
| 5 | Ankerlemma Σ(2e−h) = 78 + 2(n0+n3) | abgeleitet | Algebra von Hand und per Programm, Zähl-Identitäten an 300 Zufallspackungen: bestanden |
| 5 | genau 23 Anker-Typen | gerechnet | eigene Rechnung: 23, gleiche Nummern: bestanden |
| 6 | Grad-1-Punkt liegt in genau 5 Blöcken (Stern) | abgeleitet | von Hand nachgerechnet: bestanden |
| 7 | 4.726.816 Sterne → 39.176 Klassen, nichts verloren | gerechnet | eigene Sternzählung, eigene Automorphismengruppen (VF2), Bahnensumme = Sternzahl bei allen 23 Typen, Klassen paarweise verschieden, alle Sterne gültig: bestanden |
| 8 | jede Klasse unzerlegbar | gerechnet | eigene CNF, kissat + drat-trim: **alle 39.176 Klassen** UNSAT und VERIFIED (Protokoll GEGENPRUEFUNG_VOLLSTAENDIG_PROTOKOLL.txt) |
| Kalibrierung | zerlegbare Typen 0, 9, 22 | gerechnet | eigene CNF findet Zerlegung, Lösung direkt geprüft (20 Blöcke, 120 Paare je einmal): bestanden |

Tabellenstand heute: Brouwers Tabelle führt A(18,6,5) weiterhin als 69–72.

## Grenzen (ehrlich)

- Stufe 1 (A(17,6,4) = 20) ist aus der Literatur übernommen.
- Diese Prüfung kommt ebenfalls von einer KI. Eine Prüfung durch Fachleute steht weiter aus.
- Diese Gegenprüfung schließt die Protokoll-Lücke im README.
- Kein Lean-Beweis. Ob 70 oder 71 erreichbar sind, bleibt offen.

## Nachrechnen

```
python3 eigene_pruefung.py <repo> graphen
python3 eigene_pruefung.py <repo> sterne
KISSAT=... DRATTRIM=... python3 eigene_pruefung.py <repo> sat 100 44,46,47
python3 lemma_test.py
```
Für die vollständige Stufe 8: `sat 100000` statt `sat 100`.
