# Gegenpruefung A(18,6,5) <= 71 mit Claude Code

Inhalt: gegenpruefung.py (eigenes Pruefprogramm, nur Python-Standardbibliothek).
Daten: restgraphen.json (48 Restgraphen) und stern_<typ>.json (Symmetrieklassen der 23 Anker-Typen)
liegen im Hauptordner des Repos; das Skript findet sie von dort automatisch.

Benoetigt: Linux oder WSL (Windows), Python 3, gcc, git.
1. kissat bauen:   git clone https://github.com/arminbiere/kissat && cd kissat && ./configure && make
2. drat-trim bauen: git clone https://github.com/marijnheule/drat-trim && cd drat-trim && gcc -O2 -o drat-trim drat-trim.c
3. export KISSAT=<pfad>/kissat/build/kissat ; export DRATTRIM=<pfad>/drat-trim/drat-trim
4. python3 gegenpruefung.py kalibrierung      (muss "KALIBRIERUNG BESTANDEN" zeigen)
5. python3 gegenpruefung.py alles             (alle Kerne; Dauer: einige Stunden)
Ergebnis: gegenpruefung_ergebnis.json und letzte Zeile "ERGEBNIS: ...".
Zwischenstand bleibt erhalten; einzelne Typen: --typen 40,41
