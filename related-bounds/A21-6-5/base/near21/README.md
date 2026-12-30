# Vollständige lokale Klassifikation der 29 Vierer auf 20 Punkten

Eine Familie von 29 Vierermengen, in der kein Paar zweimal vorkommt, hat Punktgrade höchstens 6. Die Summe der Defizite gegenüber Grad 6 ist 20 · 6 − 4 · 29 = 4. Jeder Punkt vom Grad 6 hat exakt einen fehlenden Partner. Ein Punkt vom Grad 5 hat vier. Der Graph der fehlenden Paare hat 190 − 29 · 6 = 16 Kanten.

## M. Zwei Punkte vom Grad 6 treten gemeinsam in keinem Vierer auf

Fixiere ein solches Paar 18 und 19. Die je sechs Blöcke dieser beiden Punkte hinterlassen auf den 18 übrigen Punkten zwei Partitionen in sechs Tripel. Jedes Tripel der ersten und jedes der zweiten Partition haben höchstens einen Punkt gemeinsam. Damit sind die 18 Punkte die Kanten eines einfachen bipartiten Graphen mit sechs Knoten je Seite und Grad drei. Jeder Graph wird durch eine 6×6-Matrix mit drei Einsen je Zeile und Spalte dargestellt. In audit.py wird die erste Spalte auf die Zeilen 0,1,2 gebracht. Alle verbleibenden Spalten können sortiert gewählt werden. Dabei zählt nur die kleinste sortierte Spaltenfolge unter allen möglichen Zeilenpermutationen. Ergebnis sind sieben Typen, deren exakte Übereinstimmung mit den sieben Eingaben in miss.cpp das Skript prüft.

Nach den zwölf fixierten Blöcken sind auf den übrigen Punkten noch die Paare aus verschiedenen Zeilen und Spalten zulässig. Der verbleibende Graph ist regulär vom Grad 13. Gesucht sind 17 kantendisjunkte Vierercliquen. Für jeden Restgraphen mit Graden d und noch k benötigten Cliquen sei s die Summe aller abgerundeten Werte d/3 abzüglich 4k. Jeder legale Abschluss verlangt s ≥ 0. Anfangs ist s = 4.

miss.cpp fixiert einen Punkt x und verzweigt über alle noch möglichen Anzahlen seiner Cliquen. Eine Clique durch x verbraucht drei Nachbarn, also darf x höchstens c = ⌊d(x)/3⌋ Cliquen tragen. Wählt man j davon, verliert man c−j vom Spielraum s. Die Nachbarn von x werden über alle zulässigen disjunkten Dreier verteilt, die jeweils selbst ein Dreieck bilden. Die kleinste noch verfügbare Nummer wird entweder übergangen oder mit zwei weiteren zu einem Dreier ergänzt. Jede verwendete Clique verringert an allen vier Endpunkten die Kapazität um genau eins, die Zahl der noch benötigten Cliquen sinkt um eins. Die verbleibenden ungenutzten Kanten durch x werden gestrichen. Ist der Restgrad des jeweiligen anderen Endpunkts vor dem Streichen durch drei teilbar, fällt seine Kapazität um eins. Ist s schon aufgebraucht, darf ein solcher Nachbar nicht übergangen werden. Die Auswahl des nächsten Punkts nach Restgrad dient der Reihenfolge. Nach 17 gefundenen Cliquen liegt eine fertige Lösung vor.

Die sieben Gitter ergeben 25.920, 544, 282, 282, 312, 880 und 528 markierte Lösungen.

## S. Alle fehlenden Paare treffen einen Punkt vom Grad höchstens 5

Es gibt mindestens 16 Punkte vom Grad 6. Jeder davon hat einen fehlenden Partner mit kleinerem Grad. Bei nur 16 fehlenden Paaren erzwingt dies genau 16 Punkte vom Grad 6, vier Punkte vom Grad 5 und ausschließlich fehlende Paare zwischen den beiden Klassen. Der Graph der fehlenden Paare besteht aus vier disjunkten Sternen mit je vier Blättern.

Die vier Zentren treffen höchstens 20 der 29 Blöcke. Mindestens neun Blöcke bestehen also nur aus Blättern. Höchstens vier davon können die vier Blätter eines einzelnen Sterns sein. Daher existiert ein vollständig aus Blättern bestehender Block, in dem zwei Blätter p,q zu verschiedenen Sternen gehören. Setze p=18, q=19 und die übrigen beiden Blätter auf 16 und 17. Die je fünf übrigen Blöcke durch p und q bestimmen zwei Familien von je fünf Tripeln auf den 16 weiteren Punkten. Ihre Vereinigungen haben 14 gemeinsame Punkte, da die beiden fehlenden Partner verschieden sind. Die zwei nur einseitig vorkommenden Punkte 14,15 sind Zentren.

Die 5×5-Schnittmatrix der Tripel hat auf beiden Seiten die Randsummen 2,3,3,3,3. grids_check.py normiert die niedrige Zeile und Spalte, durchläuft alle Belegungen der übrigen 16 Innenfelder und bestätigt die sieben in grids.txt verwendeten Repräsentanten bis auf Zeilen- und Spaltenpermutationen. Die letzten zwei Zeilen dieser Datei betreffen andere Gitter und werden nicht verwendet.

fast.cpp fügt 18 Vierer zu den elf festgelegten Blöcken hinzu. Dabei markiert H die festgelegten Zentren, F die festgelegten Blätter. Von den verbleibenden 18 Punkten müssen vier Zentren und 14 Blätter sein. Ein Punkt ohne festgelegte Klasse wird in beiden Rollen geprüft. Jeder Punkt braucht noch genau die für seine Klasse erforderlichen fehlenden Partner, abzüglich der bereits gezählten. Die übrigen Nachbarn müssen sich in Dreier verteilen, die jeweils mit dem Punkt eine Viererclique bilden. Die Rekursion schließt für einen Punkt alle derartigen Möglichkeiten ab. Nicht durch eine solche Clique benutzte Nachbarn werden als fehlende Partner gezählt und erhalten die entgegengesetzte Klasse. Ein bereits in derselben Klasse festgelegter Nachbar und ein Nachbar ohne freie fehlende Partner sind zwingend über eine Clique zuzuordnen. Die Auswahl solcher Nachbarn zuerst beschleunigt die Suche.

Die sieben Gitter ergeben 416, 212, 88, 448, 88, 240 und 376 markierte Lösungen.

## Rückkontrolle

canon.cpp verfeinert die Punktfarben nach den Multimengen der Farbmuster der inzidenten Blöcke. Sind mehrere Punkte in einer Klasse ununterscheidbar, wird jede Möglichkeit einer Einzelauszeichnung in einer deterministisch ausgewählten Klasse erprobt. Das kleinste Bild liefert die Repräsentanten. Die Abbildungen zum gleichen kleinsten Bild liefern die Automorphismen.

audit.py erstellt sämtliche zulässigen Gitterbeschriftungen der Repräsentanten erneut, prüft alle Umbenennungen und die Automorphismen. Jede beschriftete Lösung muss genau mit der Häufigkeit der jeweiligen Gruppenordnung erscheinen. Die Bildmengen unterschiedlicher Repräsentanten sind disjunkt. Ihre Vereinigung muss exakt mit den 30.616 Ergebnissen der beiden Suchen übereinstimmen.

Ergebnis sind 57 Typen im Fall M und neun weitere im Fall S. all/reps.txt enthält pro Zeile 29 Bitmasken. Bit i bedeutet Punkt i. all/aut.txt enthält pro Zeile einen nullbasierten Typindex und die Bilder der 20 Punkte unter einem Automorphismus. Insgesamt sind es 297 Automorphismen.

Mit Bash, Linux, g++, GNU coreutils und Python ab 3.10 prüft `bash run.sh` das vollständige Verfahren in einem temporären Verzeichnis. Assertions müssen aktiviert sein. Die Ausgabe muss mit OK und Rückgabecode 0 enden.
