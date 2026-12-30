# Vergleich voller Punkte bei Länge 19

## Vollständigkeit

Sei M die Zahl der Fünfer. Punktgrade r und Paargrade λ erfüllen λ ≤ 5 und 4r ≤ 18 · 5. Für M ≥ 81 müssen mindestens sechs Punkte voll sein, denn 19 · 22 − 5 · 81 = 13. Wähle unter allen vollen Punkten einen Punkt x mit kleinstem Index seines Linktyps in ../a19/reps.txt. Dieser Index t darf bei Gleichstand mehrfach vorkommen. Benenne x in 18 und den Link in den Vertreter um. Die übrigen 18 Punkte tragen die Nummern 0 bis 17.

Die Summe aller 5−λ(x,y) beträgt 2. Mindestens 16 Partner haben Paargrad 5. Unter den ersten 16 dieser Partner müssen mindestens drei weitere volle Punkte liegen. Für M ≥ 82 reichen die ersten 11, für M ≥ 83 die ersten sechs. Diese Regeln sind unabhängig von der Wahl der Umbenennung. Der Vergleich mit t betrifft nur volle Punkte.

## Erzeugung

Fixiere einen dieser Partner y. Sein Link im Fall voller Belegung muss Typ s ≥ t haben. Für die Rolle von x in dieser Vorlage kommen nur Positionen lokalen Grades fünf in Frage. Bei einer geprüften Symmetrie, die eine Position auf eine kleinere überführt, genügt die kleinere Position. Dies folgt durch vorherige Komposition mit der inversen Symmetrie, ohne Einschränkung an die globale Packung. Die Listen aus root.py beruhen auf ../a19/aut.txt. Somit bleiben vor der Beschränkung s ≥ t genau 3.911 markierte Vorlagen.

Die fünf Fünfer durch x und y sind bereits durch x gegeben. Nach Entfernen beider Zentren sind es fünf disjunkte Dreier. Es gibt je Vorlage 5! · (3!)⁵ · 2 = 1.866.240 mögliche Zuordnungen einschließlich der Vertauschung der zwei übrigen Punkte. Eine Zuordnung darf genau dann verworfen werden, wenn sie ein verbotenes Tripel erzeugt. Die gemeinsamen Blöcke sind bereits verträglich. Zwei nicht gemeinsame Blöcke aus verschiedenen Links können nur auf ihren äußeren vier Punkten kollidieren. Im jeweils nächsten Dreier wird kein Tripel zwei neu zuzuordnende Punkte enthalten, weil andernfalls ein Paar innerhalb des Links doppelt vorkäme. Die beiden Punkte außerhalb der fünf Dreier sind von Anfang an zugeordnet. Die Tabelle blocked[i][j][k] speichert alle der 30 orientierten Zielzeilen, deren Position k mit i und j ein verbotenes Tripel bildet. Die Vereinigung dieser Masken entfernt zuverlässig alle unzulässigen Zuweisungen. Ein früherer Typ als t wird nach Wahl von x nicht mehr gebraucht.

main.cpp rechnet die ersten sechs Positionen in Standardreihenfolge. strong.cpp ordnet die Dreier für die Suche nach früh sichtbaren Bedingungen und rechnet 16 Positionen. ex.py ergänzt die Ausgabe sämtlicher Dreiecke zu recover.cpp. Beide Varianten teilen große Teile ihres Codes. Die Suche ist eine ausführbare Rechnung und kein unabhängig zertifizierter Ausschluss.

## Verträglichkeit und Endschritt

Jeder Knoten ist eine vollständige Liste der 22 Fünfer eines markierten Partners. Nur identische Listen desselben Partners werden zusammengelegt. Zwei volle Partner y und z müssen sich über alle Blöcke durch beide einig sein. Der Schlüssel besteht aus deren sortierten Masken, auf fünf Einträge mit Nullen am Ende ergänzt. Nach dem Schlüsselvergleich wird für jedes Paar verschiedener Blöcke der beiden Listen Schnittgröße höchstens zwei verlangt.

Jeder neue Knoten j sammelt seine Nachbarn aus früheren Partnerlisten. Bei Hinzunahme eines Nachbarn i wird auf einen bereits gemeinsamen früheren Nachbarn u getestet. Die Partnerlisten werden in aufsteigender Reihenfolge verarbeitet, also kommt jedes Dreieck genau einmal als u < i < j vor. Drei weitere volle Partner einer tatsächlichen Packung müssten ein solches Dreieck bilden. Die paarweise Verträglichkeit allein erzwingt keine globale Fortsetzbarkeit.

finish.py vereinigt für jedes Dreieck die vier Listen mit dem Startlink, prüft die Originaltripel und durchsucht alle 11.628 Fünfer unabhängig von den früheren Masken. Auf den übrigen 15 Punkten wird dieselbe Menge zulässiger weiterer Blöcke erneut ermittelt. Es folgen Klassen, in denen je zwei verschiedene Fünfer ein Tripel gemeinsam haben. Jede Fortsetzung enthält höchstens einen Block aus jeder Klasse. Die Klassen sind in certificates.json vollständig angegeben. check.py verlangt für jedes Dreieck eine Schranke unter 81.

## Datenformat

short.tsv und long.tsv enthalten durch Leerzeichen getrennt den Typ ab null, die laufende Partnernummer ab eins, das Partnerlabel, die Zahl der bestandenen Umbenennungen, die Zahl verschiedener Listen und kumulativ die Zahlen gleicher Schlüssel, verträglicher Listenpaare und Dreiecke pro Typ. Die letzte Spalte der langen Tabelle gibt zusätzlich die bis dahin größte Vorgängerzahl an. triangles.tsv enthält den Typ und die drei Listenindizes i, j, u sowie dreimal 22 Fünfermasken. Positive und negative Kontrollen prüfen die Endfälle. run.sh wiederholt beide Suchen. Es vergleicht alle Tabellen und ausgegebenen Dreiecke mit dem gespeicherten Stand.

## Stärkere Form des Ergebnisses

Die Reduktion setzt lediglich voraus, dass mindestens sechs Punkte voll sind. In einer festen Klasse von miteinander unverträglichen Fünfern kann ein Punkt höchstens eine zusätzliche Belegung erhalten. Für jeden Punkt v addiert check.py zum festen Grad die Anzahl der Klassen mit mindestens einem Fünfer durch v. Das ist eine Obergrenze für seinen Endgrad. Das Feld degree_upper im Zertifikat gibt diese 19 Werte an. In allen neun Dreiecken liegen höchstens fünf Werte bei 22 oder höher. Sechs volle Punkte sind daher bei jeder Familiengröße ausgeschlossen. Aus 5M ≤ 5 · 22 + 14 · 21 = 404 folgt M ≤ 80. Die Zahl fünf ist eine Obergrenze für die Anzahl voller Punkte. Ihre Erreichbarkeit wird nicht behauptet.
