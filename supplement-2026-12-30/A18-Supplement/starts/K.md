# Ein gesättigter Punkt muss mindestens drei Defizitpartner haben

**Lemma.** Seien auf 18 Punkten genau 70 Fünfermengen gegeben, von denen je zwei höchstens zwei Punkte gemeinsam haben. Dann gibt es einen Punkt, der in 20 Mengen vorkommt und mit mindestens drei anderen Punkten jeweils höchstens vier Mengen teilt.

Der Beweis benötigt zwei lokale Tatsachen aus der separaten Prüfung mit `check2.cpp`. Jeder Punkt hat Grad höchstens 20. Ferner können im Graphen der fehlenden Paare eines Links der Größe 20 keine zwei Blätter benachbart sein. Alle weiteren Schritte sind Zählargumente.

## 1. Wie viele Defizite können wenige Punkte aufnehmen?

Sei r(i) die Anzahl der Mengen durch i und λ(i,j) die Anzahl durch das Paar i,j. Für ein festes Paar brauchen die übrigen Dreiergruppen der Mengen jeweils drei verschiedene der 16 verfügbaren Punkte. Daher ist λ(i,j) ≤ 5. Wir schreiben

- e(i) = 20 − r(i) für das Punktdefizit,
- d(i,j) = 5 − λ(i,j) für das Paardefizit,
- D(i) = {j ≠ i mit d(i,j) > 0} für die Defizitpartner und K(i) = |D(i)|.

Die gesättigten Punkte i mit e(i) = 0 bilden die Menge S. Wegen ∑ e(i) = 18·20 − 70·5 = 10 gilt für m = |S| die Schranke 8 ≤ m ≤ 17. Jeder Punkt i erfüllt

    ∑ über j ≠ i von d(i,j) = 17·5 − 4r(i) = 5 + 4e(i).

Für eine Teilmenge T von k ungesättigten Punkten verbrauchen die übrigen 18−m−k ungesättigten Punkte jeweils mindestens eine Einheit Punktdefizit. Damit folgt

    ∑ über i in S, j in T von d(i,j)
      ≤ ∑ über j in T von (5 + 4e(j))
      ≤ 5k + 4(10 − (18−m−k))
      = 9k + 4m − 32 =: C(k).

Insbesondere sind C(1) = 4m − 23, C(2) = 4m − 14 und C(3) = 4m − 5.

**Gemeinsamer fehlender Nachbar.** Sei i,j ein volles Paar aus S, also λ(i,j) = 5. Die fünf Mengen des Paars lassen genau einen dritten Punkt p aus. Im Link von i ist j ein Blatt im Graphen der fehlenden Paare und p dessen Nachbar. Nach dem lokalen Resultat ist p kein Blatt. Es gilt also λ(i,p) < 5. Der vertauschte Blick auf den Link von j liefert λ(j,p) < 5. Insbesondere liegt p in D(i) ∩ D(j).

## 2. Die Annahme K ≤ 2 erzwingt einen gemeinsamen Defizitpartner

Angenommen, K(i) ≤ 2 für jedes i aus S. Da die Summe der Paardefizite für i gleich fünf ist, bleibt kein D(i) leer.

**Jedes D(i) enthält einen ungesättigten Punkt.** Wären alle Defizitpartner von i gesättigt, gäbe es mindestens m−3 ≥ 5 volle Partner j in S. Für jedes solche j müsste ein Punkt h aus D(i) auch in D(j) liegen. Jeder der höchstens zwei Kandidaten h ist selbst gesättigt und hat außer i höchstens einen weiteren Defizitpartner. Zusammen könnten sie höchstens zwei der mindestens fünf Punkte j bedienen. Daraus folgt zugleich, dass jedes i höchstens einen gesättigten Defizitpartner hat.

**Fall A.** Zwischen zwei gesättigten Punkten i und j gibt es ein positives Paardefizit. Dann ist D(i) = {j,p} und D(j) = {i,q} mit p und q ungesättigt. Jeder andere Punkt h aus S bildet mit i und mit j ein volles Paar. Also enthält D(h) weder i noch j, muss aber beide Mengen D(i) und D(j) treffen. Damit enthält D(h) sowohl p als auch q. Bei p ≠ q wäre D(h) = {p,q} für alle m−2 solchen Punkte h. Dann entfielen auf {p,q} mindestens 5(m−2)+2 Einheiten, einschließlich je einer von i und j. Das ist mehr als C(2). Folglich gilt p = q und dieser Punkt gehört zu allen D(h) für h aus S.

**Fall B.** Alle Paare in S sind voll. Die Mengen D(i) liegen außerhalb von S und schneiden sich paarweise. Gibt es eine einelementige Menge, trifft ihr Element bereits alle anderen. Andernfalls sind alle Mengen zweielementig. Fehlt ein gemeinsamer Punkt, gibt es zwei verschiedene Mengen {a,b} und {a,c} sowie eine dritte ohne a, also {b,c}. Jede weitere Zweiermenge, die alle drei trifft, liegt ebenfalls in {a,b,c}. Dann entfallen auf diese drei ungesättigten Punkte 5m Einheiten, mehr als C(3).

In beiden Fällen gibt es somit einen ungesättigten Punkt p, der für jeden gesättigten Punkt Defizitpartner ist.

## 3. Ein gemeinsamer Defizitpartner reicht nicht aus

Wähle i aus S mit kleinstem a = d(i,p). Aus 1 ≤ a und am ≤ C(1) = 4m − 23 folgt wegen m ≤ 17, dass a nur 1 oder 2 sein kann. Im Fall a = 2 folgt außerdem m ≥ 12.

Wegen der Summe fünf hat i genau zwei Defizitpartner p und q. Im Graphen der fehlenden Paare des Links von i gibt es 136−20·6 = 16 Kanten. Die 15 Punkte außer p und q sind Blätter. Da keine zwei davon benachbart sind, berühren sie genau 15 verschiedene Kanten. Die letzte Kante verbindet p mit q. Der Grad von p in diesem Graphen ist 16 − 3λ(i,p) = 1 + 3a. Somit sind genau 3a Blätter an p angeschlossen.

Wäre q gesättigt, hätte q mit i bereits seinen einzigen gesättigten Defizitpartner. Keiner der m−2 weiteren gesättigten Punkte könnte im Link von i als Blatt an q liegen, denn q wäre dann nach dem Argument zum gemeinsamen fehlenden Nachbarn auch sein Defizitpartner. Also lägen alle m−2 an p. Das widerspricht m−2 > 3a, denn für a = 1 gilt m ≥ 8 und für a = 2 gilt m ≥ 12.

Damit ist q ungesättigt. Alle m−1 anderen gesättigten Punkte sind nun Blätter im Link von i. Mindestens m−1−3a davon liegen an q, weshalb auch sie q und zugleich p als Defizitpartner haben. Zusammen mit i sind das mindestens m−3a Punkte, die alle fünf Einheiten auf {p,q} verteilen. Jeder übrige gesättigte Punkt trägt mindestens a Einheiten über p bei. Da 5 > a, beträgt der Beitrag an {p,q} mindestens

    5(m−3a) + 3a².

Für a = 1 ergibt das 5m−12 und für a = 2 ergibt es 5m−18. Beides übersteigt C(2) = 4m−14. Dieser Widerspruch beweist das Lemma.

## Anwendung auf die Startliste

Unter allen gesättigten Punkten kann das erste Zentrum x mit größtem K gewählt werden. Dann gilt K(x) ≥ 3. In der Datei `roots` haben die Zeilen 21-0, 21-1 und 22-0 den Wert 2 und die Zeile 23-0 den Wert 1. Diese vier Startfälle entfallen. Es bleiben 10 Zeilen mit K = 3, 27 mit K = 4 und 24 mit K = 5, insgesamt 61.

Die Zählung lässt sich direkt aus den 15 Vierermasken der jeweiligen Zeile prüfen. Punkt 16 hat Paargrad fünf mit x. Für j von 0 bis 15 zählt man die Masken mit gesetztem Bit j und addiert für j < 15 eins aus den fünf gemeinsamen Mengen. K ist die Anzahl der so erhaltenen Werte unter fünf.

Das Lemma betrifft die Wahl des ersten Zentrums. Gesättigte Punkte mit kleinerem K dürfen weiterhin an anderer Stelle vorkommen. Für die globale Nichtexistenz bleiben die 61 übrigen Starts zu prüfen.
