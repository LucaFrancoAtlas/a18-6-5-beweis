# Warum 134 Blöcke auf 27 Punkten ausscheiden

Ein Binärwort vom Gewicht 6 entspricht einer Sechsermenge. Zwei solche Mengen mit Schnittgröße $s$ haben Hamming-Abstand $12-2s$. Abstand mindestens 8 bedeutet also, dass kein Tripel zweimal vorkommt. Angenommen, es gibt 134 solcher Mengen, im Folgenden **Blöcke** genannt. Aus einer größeren Familie könnten wir 134 auswählen.

## 1. Vom Punkt zum Graphen

Zu jedem Punkt $p$ nehmen wir alle Blöcke durch $p$ und streichen daraus $p$. Diese Familie $L_p$ heißt Link. Ihre Fünfermengen auf 26 Punkten überdecken jedes Paar höchstens einmal. Andernfalls käme das Paar zusammen mit $p$ zweimal vor.

Jedes Vorkommen eines Linkpunkts verbraucht vier seiner 25 möglichen Partner. Sein Grad ist daher höchstens 6. Ein Punkt vom Grad 6 heißt **voll** und hat genau einen fehlenden Partner. Die unbedeckten Paare aus zwei vollen Punkten sind folglich disjunkt. Ihre Anzahl sei $a_p$.

Bei einem solchen Paar $x,y$ zerlegen die sechs Fünfermengen durch $x$ die übrigen 24 Punkte in sechs Zeilen zu vier Punkten. Bei $y$ entstehen entsprechend sechs Spalten. Eine Zeile und eine Spalte können höchstens einen Punkt gemeinsam haben. Im Raster bleiben daher je Zeile und Spalte zwei Zellen leer. Die Lücken bilden einen einfachen bipartiten Graphen vom Grad 2. Seine geraden Kreise haben zusammen zwölf Kanten, jeder mindestens vier. Bis auf Umbenennung gibt es genau vier Muster mit halben Kreislängen $6$, $4+2$, $3+3$ und $2+2+2$.

Weil $x$ und $y$ bereits voll sind, besteht jede weitere Fünfermenge aus fünf belegten Zellen in verschiedenen Zeilen und Spalten. Damit ist sie mit allen zwölf festen Mengen verträglich. Auf jedem Raster gibt es 672 solche Auswahlen. Zwei davon sind im Graphen benachbart, wenn sie höchstens eine Zelle gemeinsam haben. Eine Clique aus $k$ Knoten entspricht somit in beiden Richtungen einer zulässigen Ergänzung um $k$ Mengen.

## 2. Die beiden Zertifikate

**30 Mengen.** Bei $a_p>0$ wäre eine 18er-Clique nötig. Jede Zelle gehört schon zu zwei festen Mengen und darf viermal zusätzlich vorkommen. Von $24\cdot4$ Plätzen bleiben $24\cdot4-18\cdot5=6$ frei. Unter sieben verschiedenen Bildern einer ausgewählten Zelle durch Rastersymmetrien muss daher mindestens eines viermal vorkommen. Die inverse Symmetrie bringt es auf die ausgewählte Zelle zurück. Es genügt, dort alle verträglichen Vierergruppen bis auf nachgewiesene Symmetrien zu prüfen. Der Prüfer in `cert30` ordnet alle 7.720 Vierergruppen der vier Raster über explizite Abbildungen 1.781 Vertretern zu. Für jeden Vertreter schließt er eine 14er-Clique in der gemeinsamen Nachbarschaft aus. Daher $a_p=0$.

**28 Mengen.** Bei $a_p\ge2$ liegt das zweite Paar in verschiedenen Zeilen und Spalten. Es gibt $24\cdot17/2=204$ Möglichkeiten pro Raster. Jeder Endpunkt braucht vier weitere Mengen, die den anderen meiden. Sie verwenden die 16 möglichen übrigen Partner genau einmal. Die acht Mengen beider Endpunkte sind verschieden. Nach ihrer Wahl fehlen $28-12-8=8$ Mengen. `cert28` prüft alle Zweitpaare über explizite Abbildungen, sämtliche verträglichen Vierergruppen beider Seiten und die verbleibenden 8er-Cliquen. Jede vollständige Lösung hat $a_p=3$ und lässt keine weitere der $\binom{26}{5}=65\,780$ Fünfermengen zu. Also gilt immer $a_p\le3$.

**Vollständigkeit der Verzweigungen.** Eine korrekte Färbung mit weniger als $k$ Farben schließt eine $k$-Clique aus. Bei einer Teilfärbung muss jede $k$-Clique mindestens einen ungefärbten Knoten enthalten. In `cert30` wählt man den ersten solchen Knoten der Clique in fester Reihenfolge. Die übrigen Knoten liegen in seiner Nachbarschaft und dürfen alle früheren ungefärbten Knoten überspringen. So ist jede Möglichkeit erfasst. In `cert28` teilt man direkt danach auf, ob die Clique den gewählten Knoten enthält oder auslässt.

**29 und 31 Mengen.** Bei 29 Mengen und zwei solchen Paaren berühren höchstens 24 Mengen deren vier Endpunkte. Löscht man eine andere Menge, bleiben beide Paare erhalten. Die gelöschte Menge wäre eine verbotene Erweiterung. Daher $a_p\le1$.

Aus $5|L_p|\le26\cdot6$ folgt $|L_p|\le31$. Bei 31 fehlt zur maximalen Gradsumme genau eine Einheit. Der einzige Punkt vom Grad 5 hat fünf fehlende Partner. Die übrigen 20 vollen Punkte bilden zehn unbedeckte Paare. Höchstens zwölf Mengen berühren ein festes solches Paar. Löscht man eine andere Menge, bleibt das Paar bei 30 Mengen erhalten. Das ist ausgeschlossen. Somit gilt $|L_p|\le30$.

## 3. Dieselbe Summe müsste mindestens 10 und höchstens 9 sein

Sei $e_p=30-|L_p|$. Für ein Paar $i,j$ sei $\lambda_{ij}$ die Zahl der ursprünglichen Blöcke durch beide Punkte und $d_{ij}=6-\lambda_{ij}$. Im Link $L_i$ hat $j$ also Grad $\lambda_{ij}$ und Defizit $d_{ij}$. Ein Paar heißt positiv, falls $d_{ij}>0$. Wir setzen

$$
x_p=\sum_{j\ne p}\max(0,d_{pj}-1),\qquad X=\tfrac12\sum_p x_p,\qquad A=\sum_p a_p.
$$

Jeder Block enthält sechs Punkte, 15 Paare und 20 Tripel. Zählen liefert

$$
\sum_p e_p=810-6\cdot134=6,\quad
\Delta=\sum_{i<j}d_{ij}=6\cdot351-15\cdot134=96,\quad
F=2925-20\cdot134=245
$$

mit $F$ unbedeckten Tripeln. Davon enthalten $T_j$ genau $j$ positive Paare. Es gibt $\Delta-X$ positive Paare und jedes Paar liegt in $25-4\lambda_{ij}=1+4d_{ij}$ unbedeckten Tripeln. Also

$$
T_0+T_1+T_2+T_3=F,\qquad T_1+2T_2+3T_3=5\Delta-X.
$$

Ein unbedecktes Tripel trägt zu $a_p$ genau dann bei, wenn seine beiden Paare durch $p$ Defizit null haben. Es hat je nach Typ $j=0,1,2,3$ genau $3,1,0,0$ solche Punkte. Daher

$$
A-X=3T_0+T_1-X=2F-5\Delta+T_0+T_3\ge10.
$$

Für $e_p=0,1,2$ liefern die lokalen Schranken $0,1,3$ jeweils $2a_p\le3e_p+x_p$. Für jeden Link beträgt die Summe der Defizite $26\cdot6-5|L_p|=6+5e_p$. Davon entfallen $x_p$ auf Defizite über die erste Einheit hinaus. Also sind $20-5e_p+x_p$ Punkte voll. Für $e_p\ge3$ gilt wegen der Disjunktheit $2a_p\le20-5e_p+x_p\le3e_p+x_p$. Summieren gibt den Widerspruch

$$
10\le A-X\le\tfrac32\sum_p e_p=9.
$$

Damit folgt aus den beiden Zertifikaten und der Herleitung $A(27,8,6)\le133$. Ob es 133 Blöcke gibt, bleibt hier offen.

## 4. Was Lean prüft

In `lean/Count133.lean` entsprechen `deficit`, `missing`, `excess` und `full` den Größen $e_p,a_p,x_p$ und der Zahl voller Punkte. `exclude134` widerlegt ein Zahlenprofil für 134 Blöcke. `profileBound` zeigt für jedes Profil mit den angegebenen Voraussetzungen die Obergrenze 133. Die Übersetzung der ursprünglichen Mengen in dieses Profil, die Abdeckung der Rasterfälle und die Graphzertifikate liegen außerhalb des Lean-Beweises.

Ergänzung zum formalen Stand. Graph.lean beweist die allgemeine Korrektheit der Verzweigungs- und Färbungsregel, Sample.lean prüft damit einen konkreten der 1.781 Vertreter. Masks130.lean und Sharp28.lean rechnen zwei explizite Beispiele nach. Die vollständige Verbindung zwischen den ursprünglichen Mengen und allen geprüften Graphen ist weiterhin eine mathematische Herleitung außerhalb von Lean.
