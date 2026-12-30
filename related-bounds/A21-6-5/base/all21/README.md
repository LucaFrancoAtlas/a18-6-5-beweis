# Drei hohe Punkte auf 21 Punkten

Ein Punkt heißt hoch bei Grad 29 oder 30. Gibt es wenigstens drei hohe Punkte, wählen wir x mit dem kleinsten Typindex unter ihnen. Die fünf Typen von Grad 30 stehen zuerst, dann folgen die 66 Typen von Grad 29. Der Katalog pool21 aus ../pair wird gegen ../full21 und ../near21 abgeglichen. Der einzige Typ mit einem Partner vom lokalen Grad 4 hat außerdem zwei Partner vom Grad 5. Alle anderen Typen des Grades 29 besitzen vier Partner vom Grad 5. Kein Paar durch einen hohen Punkt hat Grad unter vier.

## Erzeugung

extended.cpp fixiert x auf Punkt 20. Für jedes der 20 möglichen y und jede Vorlage ab dem Typindex von x durchläuft es alle Rollen des Punkts x mit dem vorgeschriebenen lokalen Grad d. Nach Fortlassen von x und y verbleiben d disjunkte Dreier auf 19 Punkten aus den gemeinsamen Blöcken. Die freie Beschriftung umfasst genau (19−3d)! · d! · 6^d Zuordnungen je Rolle. Jeder neue Vierer ohne x in der Vorlage bei y liefert vier zu testende Dreier. Ist einer im Link von x schon enthalten, wird die Zuordnung sofort verworfen. Ein Tripel mit y kann zwischen den beiden Listen nur mit einem der gemeinsamen Fünfer kollidieren, deren Verträglichkeit bereits durch die interne Paarbedingung der Vorlage gesichert ist.

Bei d=6 gibt es einen freien Punkt. Die übrigen Vierer enthalten höchstens einen Punkt aus jeder Gruppe. Bei Zuordnung eines Dreiers codiert eine Bitmaske alle 36 Möglichkeiten aus Zielgruppe und innerer Permutation. Zwei bereits festgelegte Punkte eines zu prüfenden Tripels sperren genau jene Bits, die das Tripel in einem Vierer des Links von x erzeugen würden. Die sechs Bits einer verbrauchten Zielgruppe werden für spätere Schritte gelöscht. Die Reihenfolge der Gruppen ändert den Suchraum nicht. Bei d=4,5 durchläuft Weak alle freien Punkte zuerst, danach die Gruppen und ihre Permutationen. Jedes Tripel wird unmittelbar nach Belegung seines letzten Punkts geprüft, auch wenn es nur aus freien Punkten besteht.

Jeder Knoten ist die gesamte sortierte Fünferliste eines Partners. Vorne steht eine Null, falls er Grad 29 hat. Nach Entfernen identischer Listen je Position werden für y und z die sortierten gemeinsamen Fünfer verglichen. Alle Listenpaare mit gleicher gemeinsamer Liste werden anschließend direkt auf verbotene Schnittgrößen zwischen verschiedenen Fünfern getestet. Die Vereinigung der drei tatsächlichen Listen einer Lösung muss in der Kantenliste vorkommen.

| Start | Rohe Bilder | Verschiedene Listen | Gleiche gemeinsame Listen | Verträgliche Paare | Größte Summe der Gradgrenzen |
|---|---:|---:|---:|---:|---:|
| 30 | 1.904.224 | 789.540 | 869.486 | 7.840 | 527 |
| 29 | 10.622.492 | 6.716.408 | 4.705.765 | 2.907 | 531 |

Die Spalten von rows.txt geben Typindex, Schritt, Partnernummer, rohe und verschiedene Bilder sowie die kumulierten Zahlen der Treffer, Kanten und Dreiecke an.

## Schluss

control.cpp prüft unabhängig vom Partnererzeuger alle verbleibenden Punkte mit Startgrenze 30. Die größte Gradobergrenzensumme beträgt 531. Bei drei oder mehr hohen Punkten gilt daher M ≤ 106. Bei höchstens zwei hohen Punkten gilt 5M ≤ 2 · 30 + 19 · 28 = 592, daher M ≤ 118. Die 106 ist eine bedingte Grenze, deren Schärfe offen bleibt.

sum.cpp liefert eine zweite, schwächere Prüfung der Schwelle 118. Bei vollem Start sind wegen der Dreiecksfreiheit der Kandidaten keine weiteren hohen Punkte möglich. Bei Startgrad 29 gibt es keinen vollen Punkt. Daher beginnt sum.cpp mit höchstens 28 bzw. 29 je verbliebenem Punkt. Es prüft die zulässigen weiteren Fünfer durch direkten Schnittvergleich und senkt die einzelnen Obergrenzen, bis die Summe kleiner als 590 wird. Beide Programme nutzen eine verwandte Cliquensuche. Der vollständige Lauf erzeugt alle Kanten und prüft die Ausgaben anhand der SHA-256-Prüfsummen.
## Prüfung und Begründung

1. Der Startlink durch Punkt 20 entsteht durch Ergänzen von Bit 20. Die beiden anderen Mittelpunkte ergeben sich aus dem Schnitt der jeweiligen Blöcke. Der Prüfer fordert drei verschiedene Mittelpunkte, korrekte Maskengrößen, keine Wiederholung innerhalb einer Liste und übereinstimmende Angaben zu allen gemeinsam getragenen Blöcken. In der Vereinigung der festen Listen dürfen verschiedene Fünfer nie drei gemeinsame Punkte enthalten.
2. Jeder weitere Block liegt auf den verbleibenden 18 Punkten. Der Prüfer durchläuft deren Fünfermengen in aufsteigender Punktreihenfolge und verwirft jedes bereits belegte Tripel sofort. Er lässt damit genau die mit sämtlichen festen Blöcken verträglichen Fünfer übrig.
3. Für jeden weiteren Punkt v bilden die möglichen zusätzlichen Blöcke durch v einen Graphen. Zwei davon sind verbunden, wenn ihr Schnitt höchstens zwei Punkte enthält. Die in einer Lösung gemeinsam verwendeten Blöcke durch v müssen eine Clique bilden. Die Zahl der festen Blöcke durch v plus die maximale Cliquengröße ist somit eine obere Schranke für den Punktgrad. Anfangs ist für jeden dieser Punkte 30 erlaubt, denn die 20 Paare mit v haben je höchstens sechs Vorkommen, und jeder Block durch v beansprucht vier davon.
4. Zum Test einer Clique der Größe k bildet die Rekursion bis zu k−1 unabhängige Farbklassen. Decken diese alle Kandidaten ab, ist eine solche Clique unmöglich. Sonst muss sie mindestens einen ungefärbten Knoten benutzen. Die Rekursion verzweigt vollständig nach dem ersten dieser gewählten Knoten und nimmt jeweils nur dessen Nachbarn mit. Sie senkt die Zielgröße von der ursprünglichen Grenze bis zur ersten erreichbaren Größe.
5. Die Summe aller Punktgrade beträgt das Fünffache der Blockzahl. Eine Summe der oberen Schranken unter 590 schließt daher 118 Blöcke aus. Ohne `--all` endet die lokale Prüfung jeder Zeile bereits beim ersten Unterschreiten der Schwelle. Mit `--all` werden alle 18 Restpunkte geprüft. Sollte die lokale Summe nicht reichen, prüft dieselbe Cliquenroutine alle verbleibenden Fünfer gemeinsam auf die zur Erreichung von 118 benötigte Cliquengröße.

Die Ausgabe enthält pro Zeile laufende Nummer, t, i, j, die beiden ermittelten Partnerpunkte, Zahl der festen Blöcke, verbleibende Fünfer, geprüfte Restpunkte, Gradobergrenzensumme, verwendeten Schluss und Ergebnis. Rückgabecode 0 bestätigt den Ausschluss in allen übergebenen Fällen, 1 meldet offene Fälle, 2 einen Eingabefehler oder eine überschrittene Graphenkapazität. Fehlende Zeilen in einer fremd erzeugten Liste kann diese Prüfung nicht entdecken. Dazu müssen die Zeilenzahlen und die Vollständigkeit des Erzeugers separat geprüft werden.

## Gegenkontrollen

`--test` vergleicht beide eingesetzten Graphengrößen an 500 kleinen Aufgaben mit der vollständigen Teilmengensuche. Außerdem vergleicht es in zwölf Fällen die erlaubten Fünfer mit einer direkten Schnittprüfung aller 8.568 Mengen. Das Python-Skript testet ein unverändertes Beispiel und dieselbe Aufgabe mit vertauschten Partnerlisten. Es provoziert eine gekürzte Liste, einen doppelten Block, einen unzulässigen Punkt, identische Mittelpunkte und eine Tripelkollision bei erhaltener Blockgröße. Python-Assertions müssen aktiv sein.

