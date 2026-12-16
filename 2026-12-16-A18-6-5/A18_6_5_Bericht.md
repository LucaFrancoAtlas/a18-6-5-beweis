# A(18,6,5) · Rechnung zur möglichen oberen Schranke 69

16. Dezember 2026 · Technischer Bericht zur Gegenprüfung

## Fragestellung

Gibt es 70 verschiedene Fünfermengen auf 18 Punkten, von denen je zwei höchstens zwei Punkte gemeinsam haben? Für 69 Mengen sind Beispiele bekannt. Die vorliegende Rechnung untersucht die verbleibende Existenzfrage.

**Befund.** Beide eingesetzten Suchverfahren blieben in den ihnen zugewiesenen Zweigen ohne Treffer. Zusammen erfassen sie 65 Startzweige. Falls die Reduktion vollständig ist und die Programme sie korrekt umsetzen, folgt A(18,6,5) = 69. Eine unabhängige fachliche Prüfung der globalen Schlussfolgerung steht aus. Eine Prioritätsaussage ist damit nicht verbunden.

**Bitte um Gegenprüfung.** Besonders wichtig sind die Abdeckung durch die Startzweige in Abschnitt 3, die Reihenfolge der gesättigten Zentren in Abschnitt 4 und die Verträglichkeit der beiden zusätzlichen Links in den Zweigen 17-2 und 20-2. Eine erste fachliche Rückmeldung zu diesen Schritten ist auch ohne vollständige Neuberechnung hilfreich.

| Prüfschritt | Anzahl |
|---|---:|
| Linktypen | 23 |
| Abgedeckte Partnerpositionen über alle Typen | 279 |
| Vollständig geprüfte Startzweige | 65 |
| Zweite Links vor der Auswahl nach K | 559.659 |
| Zweite Links nach der Auswahl nach K | 320.660 |
| Optionen für den dritten Link | 208.817.218 |
| Treffer mit 70 Wörtern | 0 |

Die beiden Verfahren zählen Optionen vor der Wahl des dritten Zentrums. Eine Option ist eine lokale Ergänzung für ein bestimmtes Zentrum in einer bestimmten Paarung, kein vollständiger Code. Das Ergebnis verwendet für 63 Zweige full.cpp und für 17-2 und 20-2 four.cpp. Für 16 der 63 Zweige liegt jeweils ein weiterer Vergleichslauf vor. Die Protokolle allein sind kein Beweiszertifikat. Für eine unabhängige Gegenprüfung sind die Reduktion und die Programme zu prüfen und die Suchläufe nachzurechnen.

## 1. Übersetzung in ein Mengenproblem

Ein Wort entspricht einer Fünfermenge auf 18 Punkten. Der Hamming-Abstand zweier Wörter ist zehn minus der doppelten Schnittgröße. Mindestabstand sechs bedeutet also, dass kein Tripel in zwei Wörtern vorkommt. Jede größere Lösung enthält eine Teillösung mit 70 Wörtern. Eine Untergrenze von 69 und ein vollständiger Ausschluss von 70 reichen daher aus.

Die untere Schranke ist bereits aus Aw, Chee und Ling, *Six New Constant Weight Binary Codes*, https://ymchee66.github.io/home/PDF/6cwc.pdf bekannt. Die Spalten der Matrix wurden in witness69 in Bitmasken übertragen. Die Rechnung mit Ziel 69 findet auch selbst ein Beispiel (code69.json, Nummerierung 0 bis 17). Beide werden auf 69 Wörter, jeweils Gewicht fünf, 690 verschiedene Tripel und Mindestabstand sechs geprüft. Abschnitt 8 gibt die konkrete Umbenennung an.

## 2. Linkklassifikation ohne Annahme der gesuchten Schranke

Im Link eines Punkts x streichen wir x aus den Wörtern durch x. Es bleiben Vierermengen auf 17 Punkten mit Schnittgröße höchstens eins. Zunächst betrachten wir beliebige 20 solche Vierermengen, gegebenenfalls als Teilfamilie. Die Zahl der Mengen durch y ist höchstens fünf, weil die Resttripel disjunkt sind. Im Graphen der nicht abgedeckten Paare hat y Grad 16−3r(y), wobei r hier im Link gezählt wird. Der Graph hat 136−120=16 Kanten. Wegen 80 Inzidenzen ist die Summe der Defizite gegenüber fünf gleich fünf. Mindestens zwölf Punkte haben Grad eins im Graphen.

### R1
Zwei solche Blätter y,z können nicht miteinander verbunden sein. Sonst zerlegen die Mengen durch y bzw. z die übrigen 15 Punkte zweimal in je fünf Tripel. Jedes Tripel der zweiten Zerlegung trifft drei verschiedene Gruppen der ersten. Seine zwei ausgelassenen Gruppen sind eine Kante. Alle fünf Kanten bilden einen schleifenlosen 2-regulären Multigraphen auf fünf Punkten. Bis auf Umbenennung gibt es den Fünfzyklus und den Dreizyklus mit einer Doppelkante. Die Auslassungen bestimmen die Zerlegungen bis auf Umbenennung innerhalb jeder Gruppe. Für jede Form müssten zehn weitere Vierermengen existieren, die untereinander und mit den Zerlegungen verträglich sind. r1_certificate.py prüft für die beiden Kandidatengraphen mit 96 bzw. 95 Knoten den mitgelieferten Ausschlussbaum (4.891 Knoten). Jede Farbklasse ist unabhängig und kann höchstens ein Element der gesuchten Clique enthalten. Sämtliche nötigen Verzweigungen werden überprüft.

### Gemeinsames Loch und Klassifikation
Mindestens zwölf Blätter haben höchstens fünf mögliche Nachbarn. Zwei Blätter y,z teilen also ihren einzigen Nachbarn p. Das Paar yz ist bedeckt, etwa durch yzuv. Entfernt man diese Menge, so zerlegen die vier übrigen Mengen durch y und die vier durch z nach Streichen von y bzw. z dieselben zwölf Punkte in Tripel. Die 4×4-Schnittmatrix hat nur Nullen und Einsen und genau eine Null pro Zeile und Spalte. Die Nullen lassen sich auf die Diagonale legen. Das fixiert neun Mengen bis auf Umbenennung. In local.py stehen die zwölf Schnittpunkte zeilenweise auf 0 bis 11, p auf 12, u,v auf 13,14 und y,z auf 15,16.

Es bleiben 225 verträgliche Vierermengen zur Auswahl. local.py berechnet alle 6.690 Möglichkeiten, elf davon miteinander zu kombinieren. Die von den 23 Vertretern in links.txt erzeugten Bildmengen sind disjunkt und erschöpfen sie. Dazu werden alle passenden geordneten Blattpaare, alle Zeilenordnungen und beide Anordnungen von u,v betrachtet. Die Spaltenordnung ist dann fest. Zusätzlich prüft local.py alle Vierermengen auf Hinzufügbarkeit zu jedem der 23 Vertreter. Keine ist hinzufügbar. Ein Link mit 21 Mengen wäre nach Entfernen einer Menge ein erweiterbarer 20er-Link. Somit hat jeder Punkt höchstens 20 Wörter. Dieser Schritt prüft auch die hier benötigte klassische Schranke von Brouwer, https://ir.cwi.nl/pub/6883, direkt.

## 3. Auswahl und Abdeckung der 65 Startzweige

Bei 70 Wörtern ist die Summe der Defizite gegenüber 20 gleich 18·20−70·5=10. Mindestens acht Punkte sind gesättigt, also in genau 20 Wörtern. Der Paargrad λ ist höchstens fünf. Für jeden gesättigten Punkt x bezeichne K(x) die Zahl seiner Partner mit λ<5. Wähle unter allen gesättigten Punkten ein x mit größtem K(x). Jeder weitere gesättigte Punkt y erfüllt K(y)≤K(x). Alle 23 Linktypen sind zugelassen. Die Rechnung setzt keine weitere Einschränkung der Linktypen voraus. Entscheidend ist die Reihenfolge der Wahl. Erst wird in einer hypothetischen vollständigen Lösung ein maximierendes x gewählt, dann sein Link umbenannt und danach der Partner y gewählt. Jede Umbenennung erhält die Paargrade und damit auch den Maximalwert von K. Bei Gleichstand genügt ein beliebiger Maximierer.

Bei gegebenem Typ von x genügt eine Abdeckung von elf verschiedenen Partnern mit λ=5, weil höchstens zehn Punkte ungesättigt sind. Mindestens ein abgedeckter Partner y ist somit gesättigt. Die Datei coverage.json belegt diese Abdeckung durch konkrete Permutationen. audit.py prüft für jede Permutation die Bijektivität, die Abbildung der 20 Wörter auf den Typ, das Festhalten von x und das Bild von y. In jedem Typ werden mindestens elf verschiedene Bilder erreicht. Die Auswahl der Permutationen selbst ist für den Nachweis unerheblich. Die 65 Zeilen in allroots erfassen damit jede hypothetische Lösung mindestens einmal.

## 4. Wie die beiden Suchverfahren die Fälle abdecken

### Zwei Links mit fünf gemeinsamen Wörtern
In jeder Zeile von allroots stehen Typ, Zweignummer, ursprünglicher Partner und 15 Masken. In der normalisierten Darstellung sind x=17, y=16. Die fünf gemeinsamen Wörter sind x,y mit je einer der Dreiergruppen 012, 345, 678, 9/10/11 und 12/13/14. Der ausgelassene Punkt ist 15. Die 15 Masken A werden mit x versehen und vervollständigen seinen Link.

Für y fehlen 15 Wörter. Nach Entfernen von y sind dies Vierermengen auf 0 bis 15 mit Schnitt höchstens eins zu jeder Dreiergruppe und höchstens zwei zu jeder Menge in A. Untereinander dürfen sie höchstens einen Punkt gemeinsam haben. Engine E enumeriert alle solchen 15er-Cliquen. Der Vergleich L≤K ist durch die Wahl von x gerechtfertigt. Bei der Berechnung von K und L werden nur die 16 Restpunkte betrachtet, weil das Paar xy maximal ist. Damit sind 35 verschiedene Wörter fest. Die Liste D enthält genau die Fünfermengen ohne x,y, die mit diesen Wörtern verträglich sind.

### Wahl des dritten Zentrums
Für jeden der 16 Restpunkte p wird die Zahl k der noch fehlenden Wörter bis zur Sättigung berechnet. Die fünf gemeinsamen Wörter tragen genau eins bei, außer für Punkt 15, dort null. Die weiteren Beiträge kommen aus A und den 15 gewählten Ergänzungen durch y. Eine Sättigung von p erfordert eine k-Clique der um p verkürzten Kandidaten durch p aus D, mit Schnittgrenze eins. Genau diese Möglichkeiten berechnet Engine F. Bei p=15 und k=10 müssten die Paargrade von xp und yp beide fünf sein, da sie sich zu zehn summieren und jeweils höchstens fünf betragen. Weil xy ebenfalls Paargrad fünf hat, erzwingt R1 im Link von x die Überdeckung von xyp. Dies widerspricht der Definition von Punkt 15.

Die Punkte mit nichtleerer Liste werden nach Listengröße sortiert. Die Reihenfolge darf von der bereits fixierten Paarung abhängen. Sie wird vor der Wahl einer einzelnen dritten Ergänzung festgelegt. In jeder vollständigen Lösung müssen noch mindestens sechs davon gesättigt sein. Der erste tatsächlich gesättigte Punkt muss also spätestens der sechstletzte Listeneintrag sein. Nur die letzten fünf Einträge können als erster Punkt ausgelassen werden. Jede Option jedes davorliegenden Eintrags wird geprüft. Kein Punkt wird für die spätere Restlösung verboten.

### Ergänzung der restlichen Wörter
Nach Wahl der k Wörter bleiben genau 35−k weitere Wörter zu finden. G enthält alle Kandidaten aus D ohne p, die mit allen k Wörtern verträglich sind. Vor der Cliquensuche wird eine obere Schranke geprüft. Für jeden Restpunkt q werden die durch q gehenden Kandidaten gierig in Konfliktklassen eingeteilt. Der gespeicherte Schnitt jeder Klasse enthält mindestens drei Punkte. Je Klasse ist höchstens ein Kandidat wählbar. Bei Erreichen der Speichergrenze von 32 genügt die ohnehin kleinere Schranke aus dem Punktgrad von höchstens 20. Die Summe der kleineren Schranken aus Klassenzahl und freiem Punktgrad muss mindestens 5(35−k) sein. Andernfalls ist das Erreichen der Zielgröße unmöglich.

Engine G sucht anschließend eine Clique der Größe 35−k mit Schnittgrenze zwei. Ein Treffer liefert direkt alle 70 Wörter und beendet das Programm mit FOUND. Bei negativem Ausgang wird die Zeile mit den Zählern erst nach vollständiger Rückkehr aus allen Verzweigungen geschrieben.

### Vollständigkeit der Cliquensuche
In einem Aufruf mit Restziel k>0 und Kandidaten P entfernt die Suchroutine zunächst gedanklich k−1 unabhängige Mengen aus P. Die übrigen Knoten U müssen jede k-Clique mindestens einmal treffen. Ist U leer, ist der Zweig unmöglich. Sonst wird für jeden Knoten i aus U nach Entfernen der bereits behandelten Knoten rekursiv die Nachbarschaft in P mit Ziel k−1 untersucht. Jede Lösung wird beim ersten ihrer Knoten in U erfasst. Der Fall k=0 liefert den Zeugen. Alle Rechnungen verwenden ganze Zahlen und Bitmengen.


### Vier-Link-Verfahren für 17-2 und 20-2

four.cpp erzeugt die Fünfermengen direkt als 18-Bit-Masken und verwendet eine eigene Cliquensuche. Diese färbt alle Kandidaten gierig und verzweigt rückwärts über die Knoten ab Farbe k. Wie oben kann keine k-Clique allein aus den ersten k−1 Farben bestehen. Die Vollständigkeit folgt durch Zuordnung jeder Clique zu ihrem ersten bearbeiteten Mitglied.

A enthält 20 Wörter durch x. Alle mit A verträglichen Wörter ohne x werden nach Enthaltensein von y aufgeteilt. Die Cliquen der Größe 15 im y-Teil ergeben die zweiten Links. Der K-Test bleibt derselbe. B bezeichnet die 35 festen Wörter und D die noch verträglichen Wörter ohne x,y. Für jeden Punkt z werden alle vollständigen lokalen Ergänzungen aus D ermittelt. K(z)>K(x) ist unzulässig. Ohne eine verbleibende Option kann z nicht gesättigt sein. Für den ersten der mindestens sechs weiteren gesättigten Punkte wird dieselbe Ordnungsregel wie oben verwendet.

Fixiere diese erste Ergänzung a durch z. Unter den späteren Punkten müssen mindestens fünf weitere gesättigte w vorkommen. Für jeden davon müssen die neuen Wörter durch z und w in beiden Ergänzungen identisch sein. Die gemeinsamen Wörter aus B stehen schon fest. Die sortierte Liste der neuen gemeinsamen Wörter ist der exakte Indexschlüssel. Fehlt der Schlüssel bei w, scheidet w als gesättigter Partner dieser Option aus. Die restlichen möglichen Partner werden nach der Zahl passender Optionen geordnet. Von den mindestens fünf tatsächlich gesättigten Partnern ist der erste spätestens der fünftletzte Eintrag. Dementsprechend werden alle Einträge bis einschließlich dieses Eintrags als mögliche erste Wahl durchlaufen.

Die Reihenfolge der Partner darf hier von a abhängen, da a in diesem Teilzweig bereits feststeht. Bei jedem Paar von Optionen wird jede neue, nicht gemeinsame Menge durch w gegen alle Mengen aus a geprüft. Gemeinsame Mengen werden nur einmal gezählt. Die Vereinigung C umfasst nun vier vollständige Links. Jedes weitere Wort muss aus D stammen, z und w meiden und mit beiden Optionen verträglich sein. Die abschließende Cliquensuche mit Ziel 70−|C| erfasst somit jede Lösung. Ein Treffer würde sämtliche 70 Wörter ausgeben.

| Zweig | Zweite Links | Nach K | Optionen für dritte Links | Geprüfte Vereinigungen aus vier Links |
|---|---:|---:|---:|---:|
| 17-2 | 8.616 | 2.504 | 3.174.292 | 14.699.456 |
| 20-2 | 13.478 | 4.564 | 5.137.904 | 24.133.289 |

Diese beiden Zweige wurden mit einer Fassung von four.cpp mit zusätzlicher Fortschrittsausgabe auf stderr gerechnet. Die neun Spalten in ihren Protokollen sind die ersten sieben gemeinsamen Werte, die Anzahl verträglicher Vier-Link-Vereinigungen und CPU-Sekunden. counts.csv trennt die unterschiedlichen Messgrößen.

## 5. Kontrollen und Grenzen

1. Das Programm positive.cpp unterscheidet sich im Vergleich zur mitgelieferten Fassung von full.cpp nur durch die Restgröße 34−k anstelle von 35−k. Bei der Suche mit Ziel 69 sind die Annahmen zur Sättigung eine Einschränkung. Sie werden nur zur Zeugenfindung verwendet. positive_check.py kontrolliert den gefundenen Code unabhängig davon im Originalraum.
2. kernel_test.cpp prüft dieselbe Cliquenroutine für 1.224 Kombinationen aus kleinen Eingabefamilien, beiden Schnittgrenzen und Zielgrößen gegen direktes Durchprobieren sämtlicher Teilmengen. Der Test verwendet einen festen Zufallsstartwert. Die Warnung über die umbenannte main-Funktion betrifft den im Test unbenutzten Programmeinstieg.
3. four.cpp rechnet zwölf ausgewählte Zweige mit einer getrennt geschriebenen Cliquenroutine und ganzen 18-Bit-Wörtern. Nach zwei Links werden sämtliche dritten Ergänzungen gezählt und dann diejenigen mit zu vielen Defizitpartnern entfernt. Für das erste gewählte Zentrum müssen noch fünf weitere gesättigte Zentren möglich sein. Die Mengen der neuen gemeinsamen Wörter zweier Zentren müssen identisch sein. Ein Index verknüpft nur solche Listen. Die übrigen Wörter müssen paarweise kompatibel sein. Nach Wahl des vierten Zentrums wird der Rest direkt gesucht. Die ersten sieben Spalten sind mit der Hauptrechnung vergleichbar, darunter die Anzahl dritter Ergänzungen vor dem zusätzlichen Filter.
4. bound.cpp kontrolliert vier weitere Zweige. Das Loch 15 wird als mögliches drittes Zentrum weggelassen, damit bleiben mindestens fünf andere gesättigte Zentren. Nach dem dritten Link wird für jeden anderen Punkt außer 15 aus der maximal möglichen lokalen Clique ein nötiges Punktdefizit bestimmt. Sobald die Summe zehn überschreitet, kann keine Lösung mehr existieren. Diese Variante teilt Teile der Hauptimplementierung. Die Abweichung der späteren Zähler ist beabsichtigt.
5. Die zusätzlichen Kontrollläufe sind Stichproben auf Zweigebene. Sie decken gemeinsam 16 verschiedene Zweige ab. Weder sie noch die Protokolle ersetzen die Wiederholung der vollständigen Rechnung. Keine personell unabhängige Begutachtung, keine formale Verifikation und kein vollständiges SAT-Zertifikat. Der R1-Baum ist separat prüfbar. Die vorgeschlagene obere Schranke hängt von der Vollständigkeit der Reduktion sowie von der Korrektheit der Implementierung und der Ausführung ab. Keine Aussage über die Priorität des Ergebnisses.

### Vollständige Wiederholung am 16. Dezember 2026

Ein erneuter Lauf mit `python3 reproduce.py 8` aus einer frisch entpackten Kopie endete mit PASS. Bei allen 65 Zweigen stimmen alle ganzzahligen Felder der Ausgabe mit den Ausgangsprotokollen überein. Laufzeiten wurden getrennt erfasst. Die Wiederholung stammt aus demselben Arbeitskontext und nutzt dieselben Programme. Sie bestätigt die Reproduzierbarkeit. Ein systematischer Fehler in der Reduktion oder den Programmen könnte dabei unentdeckt bleiben.

Die Ordner `logs` und `replay_logs` enthalten die jeweiligen Ergebnisse. `replay.csv` gibt je Zweig das verwendete Programm, die Zahl der abgeglichenen Felder und die CPU-Zeiten an. Der Vergleich lässt sich mit `python3 verify_replay.py` ohne Neuberechnung kontrollieren. Die neutralen Dateinamen der Beispiele und des Berichts betreffen nur die Darstellung. Die Suchprogramme full.cpp und four.cpp sind bytegleich mit den wiederholten Fassungen.

## 6. Reproduktion

Vorausgesetzt sind Python 3.10 oder höher, GNU g++ mit libstdc++ für bitset::_Find_first und ein 64-Bit-System. Die Ausführung erfolgte mit Python 3.12.16 und g++ 14.2.0. Assertions aktiv lassen, weder Python -O noch C++ -DNDEBUG benutzen. Alle Kommandos im entpackten Ordner ausführen.

- sha256sum -c SHA256SUMS prüft die Auslieferung vor einer Wiederholung.
- python3 local.py kontrolliert R1, die 23 Linktypen und die Nichterweiterbarkeit auf 21.
- python3 audit.py logs prüft Abdeckung, das publizierte Beispiel und die Form und Vollständigkeit der Hauptprotokolle. Diese schnelle Prüfung führt keine globale Suche aus.
- python3 positive_check.py prüft das neu gefundene Beispiel und schreibt code69.json.
- python3 reproduce.py 8 kompiliert die Programme und rechnet alle 65 Zweige auf bis zu acht Prozessen neu. Die Zahl der Prozesse ist wählbar. Die vollständige Rechnung kann je nach Rechner länger dauern. Neue Ausgaben landen in einem eigenen Ordner. Der Vergleich lässt nur die Laufzeitspalte außer Betracht. Die Suchreihenfolge bei Gleichständen kann mit einem anderen C++-Standardbibliotheksstand variieren. Dann sind abweichende spätere Zähler eigens zu untersuchen.
- python3 compare.py vergleicht die Kontrollprotokolle. Mit --run werden beide Zusatzverfahren in ihren jeweiligen Stichproben erneut ausgeführt.
- g++ -O2 -std=c++17 -fsanitize=undefined kernel_test.cpp -o kernel_test und anschließend ./kernel_test prüft die Cliquenroutine.
- Optional erzeugt python3 mapgen.py die Startzweige und Permutationen neu. Für die Vollständigkeit genügt die direkte Prüfung der mitgelieferten Permutationen.

Die elf Spalten der Drei-Link-Protokolle sind Typ, Zweignummer, ursprünglicher Partner, K, zweite Links vor dem K-Filter, zweite Links nach dem Filter, Summe der Optionen für dritte Links, gewählte dritte Optionen, Summe der Restkandidatengrößen, Rekursionsknoten der Schlussphase und CPU-Sekunden. Alle Zähler sind Suchvorkommen, keine Isomorphieklassen globaler Codes. Die bei den Typen 1 bis 20 im Drei-Link-Verfahren benutzte Hauptfassung enthielt eine nur bei zusätzlichem Kommandozeilenargument aktive Stichprobengrenze. Sie wurde ohne Argumente ausgeführt. Die mitgelieferte Version entfernt die inaktive Testoption und erlaubt auch K=1,2 in der Eingangsassertion. Das Suchverfahren bleibt gleich.

## 7. Zusätzliche Kontrollen und kurze Rechenfenster

`python3 check_reduction.py` führt eine weitere Kontrolle ohne Import der Suchprogramme durch. Die Kontrollrechnung konstruiert für R1 die beiden 5×5-Inzidenzmatrizen, zählt die Cliquen der geforderten Größe und untersucht separat die 4×4-Anordnung mit gemeinsamem Loch. Sie kontrolliert die Partnerabbildungen und die in Abschnitt 8 angegebene Permutation. Die Verteilung der 6.690 Ergänzungen auf die 23 Vertreter wird weiterhin mit local.py geprüft.

Die Abdeckung lässt sich auch direkt auf Minimalmengen prüfen. Nach Wahl von x müssen mindestens sieben der übrigen 17 Punkte gesättigt sein. Für jeden der 23 Typen wurden alle 19.448 Siebenermengen mit den abgedeckten Partnern geschnitten. Alle 447.304 Schnitte waren nichtleer. Jede größere Menge enthält eine solche Siebenermenge. Die Kontrolle überprüft auch die Indexgrenzen für mindestens sechs bzw. fünf noch wählbare Zentren. Diese Zusatztests ersetzen keine globale Suche.

Für zeitlich begrenzte Umgebungen gibt es optional `python3 resume.py --seconds 240`. Das Programm arbeitet im entpackten Verzeichnis und speichert abgeschlossene Teile in einem Unterordner. Bei Rückgabewert 2 dasselbe Kommando im selben Verzeichnis erneut aufrufen. Ein beim Zeitablauf unvollständiger Teil zählt nicht als abgeschlossen. Der Speicher muss zwischen den Aufrufen erhalten bleiben. Das Zeitbudget ist ein Richtwert. Ein externer Abbruch kann jederzeit einen Teil unterbrechen.

Pro Zweig nummeriert die Zusatzvariante die zweiten Links vor dem K-Filter ab null und teilt sie nach Rest modulo acht auf. Jeder Teil enumeriert alle zweiten Links, verfolgt nur die zugehörige Restklasse weiter und prüft die gemeinsame Anzahl. Die Zähler nach dem Filter werden über alle Teile addiert und mit dem Originalprotokoll verglichen. Der Compiler und die Suchreihenfolge müssen bei der Fortsetzung gleich bleiben. Die Rechenzeit steigt durch das wiederholte Erzeugen der zweiten Links. Für einen einzelnen Zweig etwa `python3 resume.py --branch 17-2 --seconds 240` verwenden. Wenn ein Teil in der verfügbaren Zeit nicht fertig wird, lässt sich mit `--parts 16` eine feinere Aufteilung in einem neuen Ordner beginnen. Der Hauptlauf verwendet reproduce.py ohne diese Aufteilung. Die aufgeteilte Variante wurde an 1-1 und 17-2 mit je zwei Teilen kontrolliert. Beide Summen stimmten mit sämtlichen ganzzahligen Protokollwerten überein.

## 8. Drei Codes mit 69 Wörtern

Die beschränkte Suche nach 69 wurde in allen drei Startzweigen von Typ 8 ausgeführt. Sie liefert sogar drei paarweise nicht durch eine Koordinatenpermutation ineinander überführbare Codes. Jeder hat 12 Punkte vom Grad 20 und drei vom Grad 19. Die übrigen Grade unterscheiden die Beispiele sofort.

| Zweig | Drei kleinste Grade | Wörter | Verschiedene Tripel | Mindestabstand |
|---|---|---:|---:|---:|
| 8-0 | 14, 17, 17 | 69 | 690 | 6 |
| 8-1 | 12, 18, 18 | 69 | 690 | 6 |
| 8-2 | 13, 17, 18 | 69 | 690 | 6 |

examples69.json enthält alle drei Wortlisten. Eine Koordinatenpermutation erhält das sortierte Gradprofil. Damit gibt es mindestens drei Klassen unter Koordinatenpermutationen. Die Zahl aller Klassen und die Frage, welche Beispiele schon beschrieben wurden, bleiben offen. Das publizierte Beispiel besitzt dasselbe Gradprofil wie 8-1. Profilgleichheit allein beweist keine Isomorphie.

Zusätzlich liefert iso.py einen expliziten Isomorphismus vom veröffentlichten Beispiel zu 8-1. Die Bilder der Punkte 0 bis 17 lauten 0,7,16,11,5,4,6,3,12,13,2,9,1,8,10,17,14,15. Die Abbildung aller 69 Wörter wurde geprüft. Die anderen beiden Beispiele sind daher auch vom veröffentlichten Beispiel durch ihr Gradprofil unterscheidbar.

## 9. Ergebnisse pro Starttyp

| Typ | Zweige | K | Zweite Links | Nach K | Dritte Optionen |
|---:|---:|---:|---:|---:|---:|
| 1 | 6 | 5 | 19.478 | 19.478 | 3.067.703 |
| 2 | 6 | 4 | 41.148 | 33.483 | 15.489.486 |
| 3 | 3 | 5 | 3.000 | 3.000 | 554.518 |
| 4 | 6 | 5 | 31.790 | 31.790 | 9.177.240 |
| 5 | 6 | 4 | 59.252 | 49.552 | 33.930.350 |
| 6 | 2 | 4 | 2.360 | 1.798 | 383.412 |
| 7 | 2 | 5 | 12.894 | 12.894 | 3.738.520 |
| 8 | 3 | 4 | 17.405 | 14.358 | 4.878.573 |
| 9 | 3 | 5 | 4.340 | 4.340 | 1.264.539 |
| 10 | 1 | 5 | 1.380 | 1.380 | 389.838 |
| 11 | 2 | 4 | 17.568 | 14.986 | 7.833.054 |
| 12 | 1 | 5 | 1.508 | 1.508 | 433.082 |
| 13 | 3 | 4 | 21.803 | 18.079 | 9.887.307 |
| 14 | 3 | 3 | 31.476 | 10.551 | 9.691.691 |
| 15 | 2 | 5 | 12.740 | 12.740 | 4.240.209 |
| 16 | 3 | 4 | 36.435 | 31.007 | 20.790.548 |
| 17 | 2 | 3 | 28.860 | 9.810 | 14.912.882 |
| 18 | 2 | 3 | 31.565 | 11.202 | 13.440.258 |
| 19 | 2 | 4 | 19.989 | 16.587 | 12.888.150 |
| 20 | 3 | 3 | 55.482 | 19.475 | 32.040.158 |
| 21 | 2 | 2 | 38.812 | 1.568 | 4.263.624 |
| 22 | 1 | 2 | 29.298 | 1.068 | 5.356.926 |
| 23 | 1 | 1 | 41.076 | 6 | 165.150 |

## 10. Prüffragen

1. Ist die Klassifikation der 20er-Links einschließlich R1 vollständig?
2. Kann bei der Wahl eines gesättigten Punkts mit maximalem K oder bei der Partnerabdeckung eine Isomorphieklasse verloren gehen?
3. Decken die Schranken für den ersten wählbaren dritten und vierten Punkt alle möglichen Lösungen ab?
4. Ist die Klassenschranke in full.cpp in jedem Suchzustand gültig? Ist die Gleichheit der gemeinsamen Wörter in four.cpp korrekt implementiert?

Eine gültige Familie mit 70 Wörtern würde die vorgeschlagene obere Schranke unmittelbar widerlegen.
