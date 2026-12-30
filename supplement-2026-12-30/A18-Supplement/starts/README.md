# ATLAS · Die 70 auf 18 Punkten

28. Dezember 2026 · Reproduzierbarer rechnergestützter Beweisvorschlag · KI-unterstützt · Keine externe Begutachtung

**Behauptung.** A(18,6,5) = 69. Der obere Teil ist ein endlicher Ausschluss durch erschöpfende Suche. Seine Gültigkeit hängt an der Reduktion und der korrekten Ausführung der Programme. Eine vollständige Überprüfung verlangt die Nachrechnung. Die zwei Varianten haben einen gemeinsamen Anfang. Es liegt kein formal verifiziertes oder von einem externen SAT-Prüfer abgenommenes Zertifikat vor.

## Ausführen

Im entpackten Verzeichnis unter Linux mit GNU g++ (C++17 und libstdc++), Python ab 3.10, ohne zusätzliche Bibliotheken. Auf dem Prüfrechner liefen acht parallele Prozesse. Weniger Prozesse sind möglich. Die Prüfroutine baut in einem temporären Verzeichnis neu.

```sh
python3 verify.py
python3 verify.py --full --both --jobs 8
python3 lens.py
```

Der erste Aufruf kontrolliert die Dateien, die 69er-Konstruktion, die vollständige lokale Klassifikation, die Masken, die zwei Zusatzlemmata soweit rechnerisch nötig und synthetische Tests. Zusätzlich sucht er selbst eine 69er-Konstruktion. Er führt keine globale Negativprüfung aus. Der zweite Aufruf enthält diese Schritte und rechnet beide vollständigen Varianten nach. Mit --full allein läuft die Hauptvariante. Nur nach vollständigem Erfolg erscheint RECOMPUTED 65/65. Jeder Prozess muss mit dem erwarteten Status und allen erwarteten Ganzzahlen zurückkehren. Ein Abbruch hat keine Beweiskraft. Der letzte Aufruf misst den Effekt der Maske in 20-2. Die Vergleichsausgabe steht in lens.txt. Die Nullen nach dem siebten Feld der ersten Zeile dieses Sonderlaufs sind inaktive Zähler, da keine Schlussphase aufgerufen wird.

## Untergrenze

Ein Wort der Länge 18 und des Gewichts fünf wird durch die Menge der Einspositionen dargestellt. Zwei Wörter haben Abstand 10−2|A∩B|. Die Bedingung ist also genau, dass kein Tripel in zwei Mengen vorkommt. Die Datei witness enthält 69 dezimale Bitmasken. Bit i steht für Punkt i. Der Prüfer zählt 690 verschiedene Tripel und prüft zusätzlich jedes Wortpaar. Die 69 sind bereits aus der Arbeit von H. K. Aw, Y. M. Chee und S. Ling, [Six New Constant Weight Binary Codes](https://ymchee66.github.io/home/PDF/6cwc.pdf), bekannt. Der Suchmodus 69 dient nur dem Finden eines Zeugen. Die Sättigungsregeln für 70 sind keine Vollständigkeitsbehauptung für 69.

## Ausschluss von 70

Jede Familie mit mehr Wörtern enthält eine 70er-Teilfamilie. Nehmen wir eine solche Teilfamilie an.

1. **Lokale Klassifikation.** Die Herleitung in LOKAL.md und die Neuberechnung in check2.cpp ergeben die Höchstzahl 20 für den Grad eines Punktes und 23 Linktypen bei Gleichheit. Von den 18 Punkten haben mindestens acht Grad 20, weil nur 18·20−70·5 = 10 Einheiten fehlen. Wir nennen sie gesättigt. Als erstes Zentrum x wählen wir unter diesen einen Punkt mit größtem K, der Zahl der Partner mit Paargrad unter fünf.
2. **Abdeckung und Reihenfolge.** In jeder Klasse erreichen die Zeilen von roots mindestens elf Partnerpositionen vom Paargrad fünf durch Umbenennung. Unter den 17 Partnern sind mindestens sieben gesättigt. Deshalb trifft die erste passende Bahn einen gesättigten Partner y. Die Bahnen vor dieser Wahl sind vollständig ungesättigt. MASKEN.md begründet die Übertragung in die Koordinaten der Zeile. Die gewonnene Maske schließt Punkte nur bei der Wahl weiterer gesättigter Zentren aus. Das ist die Information, die beim Wechsel von einem Startfall zum nächsten erhalten bleibt.
3. **Zweites Zentrum.** In jeder Zeile sind x = 17 und y = 16. Fünf Wörter enthalten beide und je ein festes Tripel. Weitere 15 enthalten x. Damit steht der vollständige Link von x fest. Das Programm erzeugt alle Fünfermengen ohne x, die mit diesen 20 Wörtern verträglich sind. Unter denen mit y werden alle paarweise verträglichen 15er-Familien aufgezählt. Wir dürfen K(y) > K(x) ausschließen. Nun sind 35 Wörter fest. D enthält sämtliche noch zulässigen Wörter ohne x und y.
4. **Welche Zentren kommen infrage?** Für jede unmarkierte Position p mit bisherigem Grad g werden alle verträglichen (20−g)-Teilmengen der Wörter aus D durch p aufgezählt. Jede solche Option mit K(p) ≤ K(x) wird durch zwei Bitmengen beschrieben. Die erste nennt ihre Wörter, die zweite alle Wörter mit Konflikt zu mindestens einem dieser Wörter. Ein Konflikt liegt bei zwei verschiedenen Wörtern mit mindestens drei gemeinsamen Punkten vor. Die eigene Wortmenge wird zusätzlich beim Übergang in die Restsuche entfernt. Überlappungen zwischen gewählten Optionen werden bei der Vereinigung einmal gezählt.
5. **Abdeckung der weiteren Entscheidungen.** Mindestens sechs weitere Zentren sind nötig. Wir wählen eine Position mit kleinster nichtleerer Optionsliste, versuchen alle ihre Optionen und streichen die Position dann aus der Liste möglicher nächster Zentren. Dieser Prozess läuft, solange mindestens sechs Positionen übrig sind. In jeder hypothetischen Lösung muss das erste tatsächlich gesättigte Zentrum bis dahin vorkommen. Für eine große Restfamilie brauchen wir noch einen vierten Link. Eine Option an einem anderen Zentrum bleibt genau dann im betrachteten Pool, wenn keines ihrer Wörter der ersten Option widerspricht. Unter den späteren Zentren müssen mindestens fünf tatsächlich gesättigt sein. Dieselbe Auswahlregel mit Grenze fünf ist daher vollständig. Das Streichen einer Position verbietet kein gewöhnliches Wort durch diesen Punkt. Ein kleineres Restproblem geht sofort zum Schluss, ohne einen vierten Link zu verlangen. Die Schwellen von 53 bzw. 48 Kandidaten steuern nur diesen Wechsel.
6. **Die Existenzfrage im Konfliktgraphen.** Nach der Wahl seien U die verschiedenen neu fixierten Wörter und P die Wörter in D außerhalb von U, die mit U verträglich sind. Dann werden k = 35−|U| weitere Wörter gebraucht. Ein solcher Abschluss ist genau eine unabhängige k-Menge im Konfliktgraphen auf P. Die vorangegangene Reduktion benötigt nur die Richtung, dass eine echte Lösung mindestens einen solchen Rest erreicht. Sind weniger als k Kandidaten übrig, endet der Zweig. Das Programm prüft Größenlimits explizit und meldet zu große Eingaben als Fehler.

### Warum die Suchkerne vollständig sind

Die Aufzählung der Links in Cliques::visit baut nacheinander bis zu k−1 Klassen aus untereinander unverträglichen Wörtern. Jede gesuchte k-Menge muss mindestens einen Kandidaten außerhalb dieser Klassen haben. Für jeden solchen Kandidaten wird auf die verbleibenden verträglichen Nachbarn eingeschränkt. Bereits behandelte Kandidaten fallen für spätere Zweige fort. Somit wird jede Lösung beim ersten ihrer Kandidaten außerhalb der Klassen genau einmal erfasst. Bei k=0 wird die aktuelle Liste ausgegeben. Der Aufrufer setzt den gemeinsamen Punkt bereits in jedes Wort ein.

Im Restproblem benutzen reduce und small dieselbe Abdeckungsidee auf dem Konfliktgraphen. Zusätzlich ist der erste Kandidat v wählbar, falls alle seine noch vorhandenen Konfliktnachbarn untereinander in Konflikt stehen. In jeder unabhängigen Menge ohne v liegt höchstens einer dieser Nachbarn. Ihn kann man durch v ersetzen. Gibt es keinen, darf man bei k>0 ein beliebiges Mitglied ersetzen. Dadurch bleibt die Existenz erhalten, die Zahl der Lösungen kann sich ändern. Die Variable dom signalisiert die vollständige Aufnahme aller dieser Nachbarn in die erste Klasse. Bei höchstens 64 Kandidaten wird der induzierte Graph auf ein Maschinenwort umnummeriert. Die Ordnung ist aufsteigend. Die BMI2-Variante extrahiert die gewählten Bits je Block. Ohne BMI2 werden sie einzeln gesetzt.

alternate.cpp verzichtet in der Schlussphase auf diese Ersetzung und auf die 64-Bit-Umnummerierung. Die Variante verwendet eine andere Umschaltschwelle und eine Abdeckung durch Konfliktklassen. Falls vor der k-ten Klasse keine Kandidaten mehr vorliegen, reichen die Klassen für einen Ausschluss. Andernfalls müssen wir eine Möglichkeit aus allen nach k−1 Klassen verbleibenden Kandidaten wählen. Rekursion wie oben. Beide Varianten verwenden dieselben Startdaten, dasselbe Maskenprinzip und dieselbe Linkaufzählung. Es handelt sich nicht um zwei voneinander unabhängige Gesamtbeweise.

### Ergebnisse und Einordnung

Beide Varianten beendeten alle 65 Starts ohne 70er-Familie. Ein Treffer im Hauptprogramm würde die verifizierten Wörter mit Status 42 ausgeben. Ein Treffer der Alternativsuche führt zum Fehler und erfordert Einzelprüfung. In beiden Fällen bricht verify.py die Negativprüfung ab.

| Größe | Zahl |
|---|---:|
| Zweite Links vor der K-Regel | 559.659 |
| Nach der K-Regel | 320.660 |
| Davon mit mindestens sechs noch möglichen weiteren Zentren | 219.026 |
| Dritte Optionen vor ihrer K-Regel, mit Masken | 151.013.366 |
| Dritte Optionen nach ihrer K-Regel | 112.196.563 |
| Gewählte dritte Optionen | 16.361.527 |
| Starts ohne Bedarf für die Schlussphase | 12 |

Alle Größen sind Suchvorkommen, keine Anzahlen nichtisomorpher Lösungen. Der Vergleich mit old.csv aus ATLAS70_R6.zip verwendet dieselben 65 Startzeilen in anderer Reihenfolge. Vorher wurden 208.817.218 dritte Optionen aufgezählt. Für Zeilen ohne Maske stimmt die Anzahl einzeln überein. Das frühere Archiv hatte ebenfalls keinen Treffer für 70. Neu in diesem Versuch sind die Nutzung der früheren Bahnen als Ausschlussinformation, die gesonderte Neuberechnung der Klassifikation und die hier dokumentierten Zählargumente und Kontrollen. Keine Aussage über die wissenschaftliche Priorität oder die generelle Überlegenheit der Methode.

## Zwei zusätzliche Vereinfachungen

K.md beweist nach der lokalen Klassifikation, dass K(x) mindestens drei sein muss. K221.md verstärkt dies mit pairs.cpp und table.py. Entweder ist K(x) mindestens vier oder bei maximalem K gleich drei kann x mit den positiven Paardefiziten 2,2,1 gewählt werden. Die drei Typen mit K<3 und die beiden Typen mit Muster 3,1,1 entfallen als erste Typen. Es genügen 56 Starts. Deren Hauptläufe umfassen 108.600.000 dritte Optionen vor dem K-Test. Die Hauptprüfung hat vorsorglich alle 65 Starts ausgeführt und hängt von keiner dieser beiden zusätzlichen Aussagen ab.

## Dateiformate und Grenzen

main.txt und alternate.txt enthalten je Zeile die 18 Felder Typ, Zweignummer, K, zweite Links, zweite Links nach K, dritte Optionen, dritte Optionen nach K, Paare mit mindestens sechs möglichen weiteren Zentren, gewählte dritte Optionen, gewählte vierte Optionen, Rekursionsaufrufe der Restsuche, Ersetzungen, Abbrüche durch Klassenüberdeckung, Abbrüche vor der Restsuche aus Platzmangel, Aufrufe der Restsuche, maximale Größe von D, maximale lokale Kandidatenzahl und maximale Anzahl gespeicherter Optionen pro Zentrum in einem Paar. Der Zähler für Rekursionsaufrufe umfasst auch vorzeitig gescheiterte Knoten. Die letzten drei Felder sind Maxima. local.log enthält die separat nummerierten lokalen Klassen. Die ersten zwei Spalten der Startdatei sind Bezeichner. Die dritte Spalte wird in der globalen Suche ignoriert.

test_kernels.py ersetzt für synthetische Graphen die Ausgabe einer gefundenen Familie durch ein Testsignal. Es gleicht alle einfachen Graphen auf ein bis sechs beschrifteten Knoten in allen Zielgrößen mit direktem Durchprobieren ab. Es prüft außerdem 4.096 Projektionen über die 512 Bit. Diese Tests schützen gegen Implementierungsfehler, ersetzen aber nicht die Vollständigkeitsargumente. Der größte gemeinsame Prüfbedarf beider Programme liegt in der Auswahl der Zentren und der Übertragung der früheren Bahnen. Die Logdateien allein sind kein Beweis.

Quelle für die frühere Fassung und die Eingabedaten ist das private Arbeitsarchiv ATLAS70_R6.zip vom 16. Dezember 2026. Nur die Startzeilen und die Vergleichszähler sind daraus im Paket enthalten. Vergleich mit dem älteren Bericht A18_70.pdf vom 19. Dezember 2026.
