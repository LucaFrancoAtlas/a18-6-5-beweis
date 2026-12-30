# Gegenprüfung A(27,8,6) ≤ 133 — 24.12.2026

Unabhängige Nachrechnung mit eigenen Programmen. Kein Code aus dem geprüften Paket wurde benutzt.

## Urteil
Die Schranke A(27,8,6) ≤ 133 hält dieser Prüfung stand. Daraus folgt A(28,8,7) ≤ 532.
Stufe: Handbeweis Zeile für Zeile nachgerechnet, beide Rechner-Bausteine mit eigenem Programm bestätigt. Keine fachliche Fremdprüfung.

## Was geprüft wurde
1. Handbeweis (Zählung der fehlenden Tripel): F = 245, Δ = 96, untere Schranke 10, obere Schranke 9. Jede Gleichung nachgerechnet.
   Die allgemeine Zählformel zusätzlich an 5 echten Blockfamilien getestet (zaehlformel.txt): immer gleich.
2. Baustein 30 Blöcke (kein unbedecktes Paar voller Punkte): eigene Suche i1.c, alle vier Muster, 0 Funde,
   zusammen 2.194.365.284 Suchknoten (lauf_30_bloecke.txt).
3. Baustein 28 Blöcke (höchstens 3 unbedeckte Paare; ab 2 Paaren nicht erweiterbar): eigene Suche i2.c mit anderem Verfahren
   (4 Blöcke durch den ersten Punkt, 4 durch den zweiten, dann alle passenden 8 weiteren).
   Ergebnis: 0 / 96 / 0 / 0 Lösungen, alle 96 mit genau 3 Paaren, keine erweiterbar (direkt auf 26 Punkten über alle 65.780 Fünfermengen geprüft).
   Zwischenzahlen stimmen exakt mit dem Paket überein: Starts 121.452 / 120.560 / 113.958 / 113.856.
4. Kontrollen (kontrollen.txt): zwei verschiedene Zählwege liefern auf 8 Teilproblemen dieselbe Zahl; eine eingepflanzte Lösung wird gefunden.

## Grenzen
- Ein dritter Weg mit einem fertigen Logik-Löser (SAT) war zu langsam und wurde abgebrochen. Er zählt nicht.
- Neuheit ist nicht behauptet.

## Nachrechnen
gcc -O3 -march=native -o i2 i2.c && for t in 6 42 33 222; do ./i2 $t; done
gcc -O3 -march=native -o i1 i1.c && for t in 6 42 33 222; do ./i1 $t 18; done   (je ca. 2 Minuten)
