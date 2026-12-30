# Unabhängige Kontrolle der lokalen Reduktion für 70 Wörter

Der Prüfer benötigt nur die Startliste und GNU C++17 mit libstdc++.
Im Ordner des Prüfers ausführen und den Pfad zur Liste bei Bedarf anpassen.

```sh
g++ -O3 -std=c++17 check2.cpp -o check2
./check2 roots > masks
```

Der Prüfer baut alle lokalen Möglichkeiten neu auf. Weder gespeicherte Isomorphismen noch Suchprotokolle noch frühere Ausschlussbäume werden eingelesen. Er prüft die Vollständigkeit des Starts. Ob sich nach dem Start 70 Wörter erreichen lassen, ist eine gesonderte Frage.

## Vom Wort zum Link

Jedes Wort ist eine Fünfermenge auf 18 Punkten. Zwei Wörter teilen höchstens zwei Punkte. Streicht man aus allen Wörtern durch einen Punkt x diesen Punkt, bleiben Vierermengen auf den 17 übrigen Punkten, die sich paarweise in höchstens einem Punkt treffen. Diese Familie heißt Link von x.

Betrachte zunächst eine beliebige Teilfamilie aus genau 20 solchen Vierermengen. Eine Ecke mit Grad r nutzt in den Vierermengen 3r verschiedene Partner. Daher gilt r ≤ 5. Die Defizite 5−r summieren sich zu 17·5−20·4 = 5. Mindestens zwölf Ecken haben Grad fünf, also im Graphen der ungenutzten Paare genau einen Nachbarn. Wir nennen sie Blätter.

## Zwei Formen von Startmustern

Sind zwei Blätter y und z benachbart, partitionieren die fünf Mengen durch y und die fünf Mengen durch z jeweils dieselben 15 übrigen Punkte in Tripel. Je zwei Tripel aus verschiedenen Partitionen haben höchstens einen Punkt gemeinsam. In der 5×5-Schnittmatrix stehen pro Zeile und Spalte drei Einsen. Das Paar der beiden Nullzeilen jeder Spalte bildet eine Kante. Dieser schleifenlose Multigraph ist 2-regulär auf fünf Ecken. Bis auf Umbenennung gibt es nur einen Fünfzyklus oder ein Dreieck neben einer Doppelkante. Die Matrix legt die Punkte bis auf Umbenennung fest. Der Prüfer findet für die zwei Muster auf 95 bzw. 96 Kandidaten keine Ergänzung auf 20 Mengen.

Folglich haben die mindestens zwölf Blätter ihre fehlenden Nachbarn unter höchstens fünf anderen Ecken. Zwei Blätter y,z haben denselben fehlenden Nachbarn p. Das Paar yz wird von einer eindeutigen Menge yzuv überdeckt. Die verbleibenden vier Mengen durch y und die vier durch z teilen nach Entfernen des jeweiligen Zentrums dieselben zwölf Punkte in Tripel. Diesmal hat die 4×4-Schnittmatrix pro Zeile und Spalte genau eine Null. Durch Sortieren der Spalten kommen die Nullen auf die Diagonale. Die neun festgelegten Mengen erlauben 225 weitere Kandidaten und genau 6.690 Ergänzungen auf 20 Mengen.

## Vollständigkeit der Rechnung

Alle mit dem jeweiligen Muster verträglichen Vierermengen sind Ecken eines Graphen. Kanten bedeuten Schnittgröße höchstens eins. Der Prüfer sucht maximale Cliquen mit dem Verfahren von Bron und Kerbosch und einer Pivotwahl. Dabei sind left die noch wählbaren und seen die bereits behandelten gemeinsamen Nachbarn der gewählten Clique. Die Summe aus bisheriger Größe einschließlich Startmuster und Anzahl der wählbaren Kandidaten muss mindestens 20 sein.

Für jeden Pivot aus left oder seen enthält jede noch auszugebende maximale Clique einen Kandidaten aus left außerhalb der offenen Nachbarschaft des Pivots. Sonst könnte man den Pivot hinzufügen. Der Pivot selbst liegt außerhalb seiner offenen Nachbarschaft. Jeder solche Kandidat wird nach seinem Teilbaum von left nach seen verschoben. Damit wird jede mögliche maximale Fortsetzung genau einmal erfasst. Eine maximale Clique wird ausgegeben, wenn beide Mengen leer sind. Bei mehr als 20 Vierermengen insgesamt meldet der Prüfer einen Fehler. Jede Familie der Größe 20 mit dem betreffenden Muster ist in einer solchen maximalen Familie enthalten.

Jede Familie mit mindestens 21 Mengen hätte eine Teilfamilie aus 20 Mengen und damit nach Umbenennung ein geprüftes Muster. Außerdem kontrolliert das Programm an jedem Vertreter nochmals direkt alle 2.380 denkbaren Vierermengen auf Hinzufügbarkeit. Somit hat jeder Punkt des Originalproblems Grad höchstens 20.

## Von den Links zur vollständigen Startliste

Für jedes geordnete Blattpaar mit gemeinsamem fehlendem Nachbarn werden alle 24 Reihenfolgen der vier Zeilen und beide Anordnungen von u und v durchlaufen. Alle übrigen Bilder sind durch die Schnittmatrix festgelegt. Diese Umbenennungen ergeben die Klassen der 6.690 Familien und die Automorphismen ihrer Vertreter. Der Prüfer findet 23 Klassen. Ihre Nummern richten sich nach der eigenen Sortierung und können von denen der Eingabedatei abweichen.

Jede Zeile enthält drei Kennzahlen und 15 dezimale Vierermasken auf den Punkten 0 bis 15. Die ersten beiden Kennzahlen dienen zur Identifikation der Zeile. Für den Nachweis zählen allein die Masken und die fünf weiteren Mengen aus Punkt 16 mit je einem der aufeinanderfolgenden Tripel auf 0 bis 14. Punkt 17 ist das gestrichene Zentrum x. Der Prüfer identifiziert jede Familie über eine unabhängig ermittelte Umbenennung. Für jedes so markierte y = 16 wird nachgerechnet, welche Partnerpositionen beim Vertreter durch Automorphismen erreicht werden. Jede gezählte Umbenennung ist eine Bijektion und bildet sämtliche 20 Mengen korrekt ab.

Bei 70 Wörtern summieren sich die Punktdefizite zu 18·20−70·5 = 10. Daher gibt es mindestens acht Punkte vom Grad 20. Wähle einen davon als x, bei Bedarf mit maximaler Zahl K von Partnern mit Paargrad unter fünf unter allen Punkten vom Grad 20. Unter den übrigen 17 Punkten gibt es mindestens sieben vom Grad 20. Die 65 Zeilen erreichen insgesamt 279 Partnerpositionen und bei jedem der 23 Vertreter mindestens elf. Wegen 7+11 > 17 trifft mindestens eine dieser Positionen einen weiteren Punkt vom Grad 20. Invertieren der zugehörigen Umbenennung liefert einen Start in der geprüften Liste mit zwei gesättigten Zentren und Paargrad fünf. Die Auswahl von x bleibt dabei erhalten.
