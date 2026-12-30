# Alle Links eines vollen Punkts auf 19 Punkten

Die Dateien verwenden Bit i für Punkt i. Ein voller Punkt liegt in 22 Fünfern. Entfernt man ihn, erhält man auf 18 Punkten 22 Vierer, in denen kein Paar doppelt vorkommt. Die Summe der lokalen Grade ist 88, jeder Grad höchstens fünf. Es gibt also einen Punkt vom Grad drei oder zwei vom Grad vier. Alle übrigen Punkte haben Grad fünf.

## Warum neun Gitter reichen

Von 153 Paaren bleiben 21 unbenutzt. Im Graphen dieser Paare haben die höchstens zwei besonderen Punkte Gradsumme höchstens zehn. Also gibt es mindestens elf freie Paare aus zwei Punkten vom lokalen Grad fünf. Wähle irgendeines als 16 und 17. Entfernt man diese Punkte aus den zehn Vierern, die jeweils einen von ihnen enthalten, erhält man zwei Familien aus je fünf disjunkten Dreiern auf 16 Punkten. Jeder Dreier der ersten Familie trifft jeden Dreier der zweiten in höchstens einem Punkt.

Jede Familie verwendet 15 der 16 Punkte. Ihre Vereinigungen haben 14 oder 15 Punkte gemeinsam. Die 5×5-Schnittmatrix ist binär. Alle Zeilen und Spalten haben Summe drei, bei 14 gemeinsamen Punkten haben je eine Zeile und eine Spalte Summe zwei. In diesem Fall gibt es je einen Punkt nur in einer Familie. Im anderen Fall gibt es einen in beiden unbenutzten Punkt. Die Matrix bestimmt also die zehn Vierer bis auf Umbenennung. In grids.py sind die Zeilensätze sortiert. Für die Kanonisierung werden alle Zeilenpermutationen geprüft und die Spalten danach sortiert. Die beiden Fälle liefern sieben und zwei Klassen. Es ist nicht erforderlich, die beiden Seiten zusätzlich zu vertauschen.

## Vervollständigung und Vergleich

grid.cpp erzeugt alle Vierer auf 0 bis 15 mit Schnitt höchstens eins mit jedem vorgegebenen Dreier. Gesucht sind zwölf paarweise verträgliche Kandidaten. Das Feld ok[v] enthält die mit v **unverträglichen** Kandidaten einschließlich v. Bei noch d gesuchten Vierern legt der Algorithmus bis zu d−1 Klassen aus untereinander unverträglichen Kandidaten zur Seite. Jede mögliche Ergänzung muss außerhalb dieser Klassen einen Kandidaten besitzen. Verzweigt wird nach dem ersten solchen Kandidaten. Die beiseitegelegten Klassen bleiben für die Rekursion verfügbar. Eine vollständige Überdeckung durch d−1 Klassen schließt den Ast.

Die 18.557 Endblätter in finish.txt enthalten die Gitternummer und zwölf Vierermasken. canon.cpp verfeinert die Punktfarben iterativ nach den enthaltenen Vierern und verzweigt bei verbliebenen Gleichständen vollständig innerhalb der gewählten Farbklasse. Bei eindeutigen Farben entscheidet die lexikographisch kleinste sortierte Liste der umbenannten Vierer. Die Ausgaben reps.txt, maps.txt und aut.txt bezeichnen Vertreter, explizite Umbenennungen je Blatt und Symmetrien je Vertreter. Die Typnummern sind die Zeilennummern in reps.txt ab null. check.py prüft die expliziten Permutationen. Für die Obergrenze reichen die Überdeckung aller Blätter und die Korrektheit der benutzten Symmetrien.

Die Dateien finish.txt und maps.txt entstehen beim Aufruf von `bash run.sh` im temporären Verzeichnis. Die Vergleichswerte stehen in `rebuilt.sha256`.
