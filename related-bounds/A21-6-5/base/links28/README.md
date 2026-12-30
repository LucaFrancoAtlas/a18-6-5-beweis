# Klassifikation der 28er-Links auf 20 Punkten

Diese Teilrechnung untersucht insbesondere das Profil mit einem Punkt x vom Grad 30 und zwanzig Punkten vom Grad 28 bei 118 Fünfern auf 21 Punkten ohne wiederholtes Tripel. Jeder der zwanzig Links an den übrigen Punkten muss in der folgenden Tabelle vorkommen. Eine globale Fortsetzung ist damit noch offen.

| Klasse | Markierte Funde | Nichtisomorphe Typen | Automorphismen insgesamt |
|---|---:|---:|---:|
| M | 453.690 | 73.982 | 74.498 |
| S | 118.285 | 17.185 | 17.572 |
| Gesamt | 571.975 | 91.167 | 92.070 |

Die sechs S-Zweige der Ankergrade 0 bis 5 lieferten der Reihe nach 0, 0, 0, 92, 14.186 und 104.007 markierte Funde. Genau 15 Typen haben Mindestgrad 3. Jeder dieser 15 Typen enthält einen Punkt vom Grad 3, fünf vom Grad 5 und vierzehn vom Grad 6. profiles.py überprüft diese Gradverteilungen und die Kataloggrenze anhand aller Vertreter. profiles.txt enthält die vollständige Tabelle.

## Lokale Klasse M

Ein Link von Grad 28 besteht aus 28 Vierern auf 20 Punkten. Kein Paar tritt zweimal auf. Ein Partner hat lokalen Grad höchstens 6. Die Summe der lokalen Defizite gegenüber 6 beträgt 20 · 6 − 28 · 4 = 8. Also haben mindestens zwölf Partner Grad 6. Jeder davon hat genau einen Partner, mit dem er in keinem Vierer vorkommt. In Klasse M existiert ein solches fehlendes Paar, dessen beide Enden Grad 6 haben.

Fixiere dieses Paar als 18,19. Die zwölf Vierer durch die beiden Punkte liefern zwei Tripelpartitionen auf den übrigen 18 Punkten. Die Tripel verschiedener Partitionen schneiden sich in höchstens einem Punkt. Die 18 Punkte liefern daher die Kanten eines bipartiten kubischen Graphen mit sechs Knoten je Seite. Die sieben Formen sind dieselben wie in der separaten Klassifikation der 30er-Links. Man kann sie nachbilden, indem man sechs sortierte Dreier-Teilmengen von sechs Zeilen mit Wiederholung wählt, jede Zeile genau dreimal fordert und unter allen Zeilenpermutationen die kleinste sortierte Spaltenfolge nimmt. Sie stehen in runM.cpp. gridcheck.py rekonstruiert die sieben Formen vollständig. Die Bahnen der sortierten Spaltenfolgen unter den Zeilenpermutationen haben Größen 10, 90, 120, 60, 60, 180 und 30.

Die restlichen 16 Vierer sind kantendisjunkte Vierercliquen auf einem Graphen mit 18 Punkten, in dem Paare verschiedener Zeile und Spalte zulässig sind. Für den Restgraphen mit Graden d und noch k benötigten Cliquen ist der Spielraum die Summe aller ⌊d/3⌋ abzüglich 4k. Zu Beginn beträgt er 18 · 4 − 4 · 16 = 8. Ein negativer Spielraum ist unmöglich.

Die Suche legt einen Punkt fest und verteilt seine Nachbarn auf disjunkte Dreier, die jeweils zusammen mit dem Punkt eine Clique bilden. Sie testet alle Anzahlen von Dreiern zwischen der lokalen Kapazität ⌊d/3⌋ und dieser Kapazität abzüglich des verbleibenden Spielraums, begrenzt auf 0 bis k. Jede verwendete Clique verbraucht eine Kapazität an jedem ihrer vier Punkte. Nicht verwendete Kapazitäten am festgelegten Punkt verbrauchen Spielraum. Jede dort nicht verwendete Kante senkt die Kapazität des anderen Endpunkts genau dann, wenn dessen Restgrad vorher durch drei teilbar war. Ohne verbleibenden Spielraum darf dieser Nachbar daher nicht übergangen werden. Die Auswahl der nächsten Punkte nach Grad ist eine Reihenfolge.

sym.py erzeugt Symmetrien der ersten beiden Partitionen, auch mit Vertauschung der beiden Seiten. Der erste Verzweigungspunkt wird so gewählt, dass möglichst viele davon ihn fixieren. Nach Belegung seiner Dreier wird jeweils nur ein lexikographisch kleinstes Bild unter den ihn fixierenden Permutationen weiterverfolgt. Das Programm prüft, dass jede verwendete Permutation diesen Punkt fixiert und den gesamten Restgraphen erhält. Daher ist jeder zulässige Restabschluss auch nach der Umbenennung zulässig.

canon.cpp trennt die so erhaltenen Viererfamilien durch Farbverfeinerung und vollständige Einzelauszeichnung aller Alternativen einer nicht aufgelösten Farbklasse. Das lexikographisch kleinste Bild liefert den Vertreter. audit.cpp kontrolliert alle konkreten Abbildungen der Suchausgaben und alle ausgegebenen Automorphismen sowie die Definition von M. Für die Vollständigkeit des Suchraums wird der beschriebene Rekursionsbeweis benötigt.

## Komplementäre Klasse S

In S fehlt kein Paar aus zwei Punkten vom Grad 6. Wir bezeichnen die Punkte vom Grad 6 mit F und die übrigen mit H. Die mindestens zwölf fehlenden Partner der F-Punkte liegen sämtlich in H. Wegen |H| ≤ 8 müssen zwei Punkte p und q aus F denselben fehlenden Partner h besitzen. Sie liegen in einem gemeinsamen Vierer. Wir setzen p = 18, q = 19, h = 15 und nehmen 16, 17 als dessen beide weitere Punkte.

Die übrigen fünf Dreier je Seite sind zwei Partitionen derselben 15 Punkte. Ihre 5×5-Schnittmatrix ist kubisch. Ihr Komplement ist eine Vereinigung gerader Kreise auf zehn Knoten, also ein Zehnerkreis oder ein Vierer- und ein Sechserkreis. grids.txt liefert beide Gitter und gridcheck.py kontrolliert die Vollständigkeit mit Bahngrößen 10 und 12. symS.py erzeugt Symmetrien der Gitter wie für M und erlaubt zusätzlich die Vertauschung von 16 und 17. Alle benutzten Symmetrien fixieren h und erhalten die elf Startblöcke bis auf eine eventuelle Vertauschung von p und q.

### Wahl von h

Wir können unter den Punkten von H mit mindestens zwei fehlenden Partnern in F einen Punkt h kleinsten Grades wählen. runS.cpp behandelt die Grade 0 bis 5 getrennt.

* Hat ein Punkt Grad höchstens 3, fehlen ihm mindestens zehn Partner. Wegen des Defizits von mindestens drei gibt es höchstens fünf weitere H-Punkte. Er ist also als h wählbar. Die Grade 0 bis 2 sind auch unabhängig durch Douglas Stinson, [Determination of a Packing Number](https://cs.uwaterloo.ca/~dstinson/papers/J1.pdf), Satz 5.1, ausgeschlossen. Nach Löschung dieses Punktes wären mindestens 26 Vierer auf 19 Punkten übrig. Das Maximum ist 25.
* Bei der Wahl von h mit Grad 4 genügt es, nach Lösungen mit Mindestgrad 4 zu suchen.
* Bei der Wahl von h mit Grad 5 könnte ein anderer Punkt v dennoch Grad 4 haben. Dann fehlen ihm sieben Partner, darunter höchstens ein F-Punkt. Mindestens sechs weitere Punkte liegen also in H. Wegen der Defizitsumme acht sind es genau sechs. Alle sechs, darunter h, müssen demnach fehlende Partner von v sein. Ein Punkt vom Grad 4 kommt daher nur unter den beiden Restpartnern infrage, die h zusätzlich zu p und q fehlen. Die Maske allow4 enthält diese beiden Stellen.

Die Fallwahl ist eine hinreichende Überdeckung. Zusätzliche gültige Lösungen aus früheren Zweigen dürfen in späteren Zweigen erneut erscheinen. Die abschließende Kanonisierung entfernt solche Wiederholungen.

### Kapazitäten in S

Die elf Startblöcke lassen 17 Vierer offen. Im Restgraphen haben 15 Punkte Grad 13, zwei Punkte Grad 16 und h Grad 17. Der Spielraum ist damit 15 · 4 + 2 · 5 + 5 − 4 · 17 = 7. runS.cpp wählt h zuerst. Bei allen weiteren Entscheidungen werden wie in M die noch durch einen Punkt verlaufenden Cliquen gemeinsam festgelegt.

Bei einem aktiven Punkt können bereits m fehlende Partner endgültig feststehen. Sein Restgrad d erfüllt d + m ≡ 1 (mod 3). Die Maske fresh erfasst m = 0. Die Maske can erfasst m = 0 oder den Fall m = 1 mit bereits festgelegtem fehlendem Partner in H. Nur dann kann der Punkt Grad 6 erreichen. Bei m = 1 mit fehlendem Partner in F gilt die Maske penalty. Wäre auch der Punkt selbst voll, läge ein fehlendes Paar innerhalb von F vor. Er muss daher in H liegen. Er darf höchstens d/3 − 1 Cliquen aufnehmen. Bei d = 0 ist dieser Zustand unzulässig. In allen übrigen Fällen verwenden wir wie in M die Kapazität ⌊d/3⌋.

Bei Kapazität k und j gewählten Cliquen sinkt der Spielraum zunächst um k − j. Genau dann wird der Punkt selbst voll, wenn er in can liegt und j = k gilt. Für einen geforderten Mindestgrad a ist j ≥ k − b + a notwendig, wobei b = 6 für Punkte in can und b = 5 für alle weiteren Punkte gilt. Das folgt daraus, dass selbst bei Verwendung aller k Cliquen der Gesamtgrad b nicht überschreiten kann.

Die gewählten Cliquen verringern die Restgrade aller betroffenen Nachbarn jeweils um drei. Daher lassen sich die Kosten jeder übersprungenen Kante schon vor der Wahl bestimmen. Sie kosten eine Einheit, wenn der Nachbar Restgrad durch drei teilbar und keinen Abzug penalty hatte. Bei aktivem Abzug sinkt die unbereinigte Kapazität ebenfalls, aber der Abzug entfällt durch den zweiten fehlenden Partner. Ein zusätzlicher Kostenfall tritt bei einem vollen gewählten Punkt und einem Nachbarn in fresh auf, weil dort erstmals penalty entsteht. Die Maske charge vereinigt die beiden disjunkten Kostenfälle. Können selbst 3j gewählte Nachbarn nicht genügend Kosten vermeiden, entfällt der Zweig. Im Abschluss werden die verbliebenen ungeklärten Paare unter den vollen Punkten ausgeschlossen.

## Katalog und Kontrolle

reps.txt enthält pro Zeile 28 dezimale Vierermasken. Bit i bezeichnet Punkt i. Die ersten 73.982 Zeilen sind M, die weiteren S. aut.txt enthält je Zeile die nullbasierte Typnummer und die 20 Punktbilder. distribution.txt gibt die Anzahl von Punkten unter Grad 6, die Zahl der fehlenden Paare zwischen zwei Punkten vom Grad 6 und die Typenzahl dieser Klasse an. Die Zeilen mit zweitem Eintrag null gehören zu S. only3 enthält die separate Teilmenge mit Mindestgrad 3 und eigener Nummerierung.

audit.cpp prüft auf allen Rohfunden sowohl die Abbildung auf den gespeicherten Vertreter als auch die Automorphismen und die Zugehörigkeit zur jeweiligen Klasse. Das belegt die konkreten Identifizierungen. Die Aussagen über Vollständigkeit und Isomorphiefreiheit beruhen zusätzlich auf den obigen Suchargumenten und der vollständigen Einzelauszeichnung in canon.cpp.

## Zusätzliche Rechnung am vollen Punkt

Die ersten fünf Zeilen von pool21 enthalten die fünf vollen Linktypen. Bei einem festen fehlenden Paar y,z im Link von x ist xyz unbedeckt. Jeder Fünfer durch y,z besteht aus diesen beiden Punkten und einem Dreier auf den übrigen 18 Punkten. Ein solcher Fünfer darf jeden Vierer im Link von x höchstens zweimal treffen. Genau 264 Dreier erfüllen dies für jedes der 50 Paare. Die gewählten Dreier müssen disjunkt sein.

triples.cpp zählt für jede Teilmenge die möglichen Familien nach Anzahl ihrer Dreier. Der kleinste noch verfügbare Punkt bleibt frei oder liegt in einem der ihn enthaltenden zulässigen Dreier. Dies sind disjunkte vollständige Alternativen. tri.txt enthält je Zeile Typ, Paar, erlaubte Dreierzahl und die Familienzahlen für Größe 0 bis 6. Bei Paargrad 6 verbleiben je nach Paar 329.464 bis 333.871 Partitionen von 190.590.400 ungefilterten. Dann sind die Links von y und z beide in M, weil das jeweils fehlende Paar aus x und dem anderen Punkt zwei lokale Grade 6 besitzt. Die übrigen Blockbedingungen sind weiterhin zu prüfen.

## Reproduktion

Der vollständige Lauf rekonstruiert die Gitter, die Symmetrien, die Suchergebnisse und alle Kataloge. Er vergleicht die kleineren Ausgaben byteweise und die großen Dateien reps.txt und aut.txt über SHA-256.
