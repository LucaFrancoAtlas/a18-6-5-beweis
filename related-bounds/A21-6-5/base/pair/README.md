# Zwei festgelegte Punkte

Bei drei hohen Punkten auf 21 Punkten sind höchstens 106 Blöcke möglich. Daher können wir für M=118 nach Festlegung zweier solcher Zentren x,y alle weiteren Punktgrade durch a=28 beschränken. Der gesamte freie Spielraum nach unten beträgt

    s = r(x) + r(y) + (n−2)a − 5M.

| n | Grade x,y | Paargrad d | s | Benötigte Fehlstellen | Geprüfte Belegungen | Zweiter Schritt |
|---:|:---:|:---:|---:|---:|---:|---:|
| 21 | 30,30 | 6 | 2 | 3 | 220 | 1 |
| 21 | 30,29 | 6 | 1 | 2 | 44.800 | 1 |
| 21 | 29,29 | 4 oder 5 | 0 | 1 | 175.828 | 0 |

Jede Zeile dieser Tabelle scheidet aus. Die Zeile mit 29,29 lässt Paargrad 6 offen. Als Fehlstelle zählt ein Punkt, dessen Grad a unmöglich ist. Da der Spielraum ganzzahlig ist, bilden s+1 verschiedene Fehlstellen einen Widerspruch.

## Alle Anfangsbelegungen

Wähle für x den kleineren Typindex der beiden, bei 21 mit den fünf Typen von Grad 30 zuerst. Nummeriere x als n−1. Die Liste an x besteht aus Vierermasken. Die d gemeinsamen Blöcke durch x,y enthalten je einen Dreier aus den anderen n−2 Punkten. Sie sind disjunkt, da ein zusätzlicher gemeinsamer Punkt ein wiederholtes Tripel mit x,y ergäbe. Für die Rolle x in der Liste bei y kommen alle Stellen mit lokalem Grad d in Betracht. Man kann je Bahn unter Automorphismen einen Vertreter nehmen. Es gibt d! Anordnungen der Dreier, je 3! innere Anordnungen und (n−2−3d)! Zuordnungen der freien Stellen. Sobald ein bereits belegtes Tripel wiederholt wird, scheiden alle Fortsetzungen dieser Zuordnung aus.

Bei d=6 auf 21 werden Permutationen mehrerer Dreier parallel durch Bitmasken getestet. Jede zu prüfende Dreiermenge in einem Vierer des zweiten Links trifft jeden der gemeinsamen Dreier höchstens einmal. Zwei bereits platzierte Positionen bestimmen daher die für die letzte Position verbotenen Bilder. Die übrigen Fälle verwenden direkte Zuordnungen. Nach Sortieren der vollständigen Fünferlisten werden identische Listen zusammengefasst. Innerhalb des ersten Links genügt die kleinste Position von y aus ihrer Bahn, danach die kleinste Liste unter den Automorphismen, die auch y fixieren. Jedes benutzte Bild wird als Automorphismus überprüft. Die Auswahl der Reihenfolge hat keine mathematische Wirkung.

Bei 21 verwendet der Fall 30 den Generator aus align21 mit anschließendem pair.cpp. Für 29,29 mit d=4,5 übernimmt weak21.cpp beide Schritte. check.py prüft die Vollständigkeit der Positionen getrennt von der Suche anhand der gespeicherten Tabellen aus all21. Vor Reduktion der Positionen und der Listen durch die Symmetrie des ersten Links waren es 789.540 + 239.813 Listen. Diese Anzahlen umfassen Punktbenennungen und sind keine Anzahl von Isomorphieklassen.

## Der lokale Widerspruch

Führe die Fünfer der Zentren ohne doppelte gemeinsame Blöcke zusammen. Streiche x und y. Jeder feste Block hinterlässt drei oder vier Punkte. Ein weiterer Fünfer muss vollständig auf den n−2 übrigen Punkten liegen. Verboten sind alle darin enthaltenen Tripel der festen Blöcke, insbesondere alle vier Tripel jedes projizierten Vierers. Diese Regel ist exakt, weil nur die Restpunkte in einem neuen Block vorkommen können.

Für einen übrigen Punkt w mit bisherigem Grad a₀ werden alle zulässigen weiteren Fünfer durch w gebildet. Nach Streichen von w sind zwei davon verträglich, wenn ihre Vierer höchstens einen Punkt gemeinsam haben. Erreichbarkeit von a erfordert eine Clique der Größe k=a−a₀ im Verträglichkeitsgraphen. Hier ordnet die Suche die Punkte nach der Anzahl erlaubter Kandidaten plus 12a₀.

Das Ausschlussverfahren in solver.h und tiny.h wählt bis zu k−1 unabhängige Mengen der Reihe nach. Jede k-Clique enthält einen übrigen Knoten. Für jeden solchen Knoten i wird der Fall behandelt, dass er der erste gewählte Restknoten ist. Im rekursiven Aufruf bleiben seine Nachbarn aus der gesamten noch zulässigen Kandidatenmenge, einschließlich der zuvor gebildeten Farbklassen. Das ist eine vollständige Zerlegung. Die Basisschwelle im ersten Aufruf ist immer positiv, da höchstens 12 Blöcke durch w festliegen. Der Rekursionsstopp bei k=1 ist ausreichend.

Bei zu vielen Kandidaten für den jeweiligen Bitvektor oder erreichtem Knotenlimit kehrt die Suche mit »möglich« zurück. Es gibt drei Durchgänge mit Grundlimit 25.000 bzw. 16.000 und den Faktoren 1, 4 und 50. Ein Abbruch begründet nie einen Ausschluss.

## Letzte Belegungen

bridge.cpp liest die zwei verbliebenen Belegungen neu als ursprüngliche Fünfer. Wähle s+1 Restpunkte mit kleinen Kandidatenmengen. Mindestens einer muss Grad a erreichen. Für jeden möglichen solchen Punkt u durchläuft das Programm alle verträglichen Ergänzungen auf genau a. Nach Festlegung der ganzen Liste bei u genügt derselbe Widerspruch an s+1 weiteren Punkten. Dabei läuft die Cliquensuche mit umgekehrter Farbreihenfolge ohne Knotenlimit. Sämtliche Belegungen enden mit CLOSED. Die Ausgabe enthält Typ, Partnerposition, Listenindex und s+1, dann je u die Position, Kandidatenzahl, Zahl vollständiger Ergänzungen und Arbeitsschritte. Bei 21 ergeben sich zusammen sechs vollständige Ergänzungen in diesen Teilprüfungen.

## Wiederholung

Der vollständige Lauf rekonstruiert die Listen und die lokalen Ausschlüsse. Die 21er-Summen enthalten Typ, Position, Listen, Vertreter, davon voller Partner, Aufrufe, Knoten und Durchlässe. Das Paket enthält keine formalen Widerlegungszertifikate für jeden lokalen Graphen. Die Vollständigkeit erfordert Prüfung der Suchlogik.
