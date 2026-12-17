# A(18,6,5) — Computational bounds for binary constant-weight codes

**Luca Franco · Documentation updated 17 December 2026**

## English

Let A(n,d,w) denote the maximum size of a binary code of length n, minimum Hamming distance d and constant weight w. Equivalently, A(18,6,5) is the maximum size of a family of 5-subsets of an 18-element set with pairwise intersection at most two.

**Published literature baseline:** [Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html), checked 17 December 2026, lists 69 ≤ A(18,6,5) ≤ 72. The lower bound 69 is due to [Aw, Chee and Ling (2003), Six New Constant Weight Binary Codes, Ars Combinatoria 67, 313–318](https://combinatorialpress.com/ars-articles/volume-067-ars-articles/six-new-constant-weight-binary-codes/).

### Result 1 — A(18,6,5) ≤ 71: exclusion of 72 codewords

**Original dated fingerprint: 7 December 2026. Separate computational re-check log: 9 December 2026.**

The reported reduction classifies 48 leave graphs, restricts the anchor to 23 types and reduces 4,726,816 stars to 39,176 classes. The reported computations use CP-SAT and CaDiCaL with DRAT checking; a separate re-check uses a different encoding and Kissat with drat-trim. The published re-check log contains 39,176 distinct UNSAT_VERIFIED records.

**Status:** certificate-supported computation as documented, subject to correctness and completeness of the reduction and encoding; not peer-reviewed or formally verified end to end.

- [Result 1: full bilingual research record and review request](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/2)
- [Pinned original detailed proof and reproduction guide](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/README.md)
- [Re-check log](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/gegenpruefung/GEGENPRUEFUNG_VOLLSTAENDIG_PROTOKOLL.txt) · [Dated original archive fingerprint](https://github.com/LucaFrancoAtlas/a18-6-5-fingerabdruck)

### Result 2 — Proposed A(18,6,5) = 69: exclusion of 70 codewords

**Original public issue: 16 December 2026.**

The reported global search covers 65 roots without a 70-word witness. All 65 were reportedly replayed with the same programs and matching integer counters; 16 roots have additional comparison runs. If the reduction is exhaustive and the computation is correct, the known lower bound 69 makes the exact value 69. The package also contains three 69-word examples with distinct point-degree profiles.

**Status:** proposed exact value pending independent mathematical review and independent global reproduction. No complete separately checkable global exclusion certificate. Replaying the same implementation does not prove its correctness.

- [Result 2: full bilingual research record and review request](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1)
- [Pinned technical report](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/2026-12-16-A18-6-5/A18_6_5_Bericht.md) · [Short report](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/2026-12-16-A18-6-5/A18_6_5_Kurzbericht.pdf) · [Verification package](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/2026-12-16-A18-6-5/A18_6_5_Pruefpaket.zip)
- Recorded ZIP SHA-256: `d9f4d9e00b9352b04532f634be6ed8a4fe145255634e9cbc809503e0e8eaa250`

Neither result is claimed to be accepted by the literature or peer-reviewed. The original source, reports and historical documentation remain available at [the pinned commit](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/commit/3595d7bff5d10db0b4d6b1e6b57742c0c64737db). This documentation revision does not constitute a new full computation.

---

## Deutsch — Rechnerische Schranken für binäre Konstantgewichtscodes

A(18,6,5) bezeichnet die maximale Anzahl von binären Wörtern der Länge 18, des Gewichts 5 und mit paarweisem Hamming-Abstand mindestens 6. Gleichwertig gesucht ist die größte Familie von Fünfermengen auf 18 Punkten, deren paarweise Schnitte höchstens zwei Punkte enthalten.

**Literaturstand:** Brouwers Tabelle nennt am 17.12.2026 weiterhin 69 ≤ A(18,6,5) ≤ 72. Die Untergrenze 69 stammt aus der Arbeit von Aw, Chee und Ling (2003); Quellen siehe oben.

### Ergebnis 1 — A(18,6,5) ≤ 71: Ausschluss von 72 Codewörtern

**Ursprünglicher Fingerabdruck: 07.12.2026. Getrenntes Gegenprüfungsprotokoll: 09.12.2026.**

48 Restgraphtypen, davon 23 Ankertypen; 4.726.816 Sterne, reduziert auf 39.176 Klassen. Die dokumentierte Rechnung verwendet CP-SAT und CaDiCaL mit DRAT-Prüfung; die getrennte Gegenrechnung eine andere Kodierung und Kissat mit drat-trim. Im veröffentlichten Protokoll stehen 39.176 unterschiedliche UNSAT_VERIFIED-Einträge.

**Status:** dokumentierte zertifikatsgestützte Rechnung, abhängig von der Korrektheit und Vollständigkeit der Reduktion und Kodierung. Keine fachliche Begutachtung oder formale Ende-zu-Ende-Verifikation.

[Ergebnis 1 mit Beweiskette, Prüfanleitung und Quellen](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/2) · [Ursprüngliche ausführliche Darstellung](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/README.md) · [Gegenprüfungsprotokoll](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/gegenpruefung/GEGENPRUEFUNG_VOLLSTAENDIG_PROTOKOLL.txt).

### Ergebnis 2 — Vorgeschlagenes A(18,6,5) = 69: Ausschluss von 70 Codewörtern

**Ursprünglicher öffentlicher Eintrag: 16.12.2026.**

Laut Bericht endeten alle 65 Startzweige ohne einen 70er-Code. Bei der Wiederholung mit denselben Programmen stimmten die ganzzahligen Zähler überein; zu 16 Zweigen existieren zusätzliche Vergleichsläufe. Bei vollständiger Reduktion und korrekter Ausführung folgt mit der bekannten Untergrenze der exakte Wert 69. Das Paket enthält zudem drei 69er-Codes mit unterschiedlichen Punktgradprofilen.

**Status:** vorgeschlagener exakter Wert; fachlich unabhängige Prüfung und unabhängige vollständige Neuberechnung stehen aus. Kein globales, separat prüfbares Ausschlusszertifikat.

[Ergebnis 2 mit Beweiskette und Gegenprüfungsfragen](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1) · [Technischer Bericht](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/2026-12-16-A18-6-5/A18_6_5_Bericht.md) · [Prüfpaket](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/2026-12-16-A18-6-5/A18_6_5_Pruefpaket.zip).

Die Originalberichte, Quellprogramme, Prüfpakete und frühere Dokumentation bleiben unverändert im [datierten Quellstand](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/tree/3595d7bff5d10db0b4d6b1e6b57742c0c64737db) erhalten. Keine Aussage über Priorität, Peer-Review oder Übernahme in die Literatur. Die Überarbeitung der Dokumentation ist keine erneute vollständige Rechnung.
