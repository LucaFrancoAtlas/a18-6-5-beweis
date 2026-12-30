# Wie die Reihenfolge der Startzeilen weitere Einschränkungen liefert

`check2.cpp` prüft die lokale Klassifikation und die Abdeckung. Zusätzlich gibt es pro Eingabezeile drei Dezimalzahlen aus. Die ersten beiden sind die Kennzahlen der Zeile. Die dritte Zahl ist eine Bitmaske. Die Reihenfolge der Eingabezeilen legt die Masken fest. Nach einer Umsortierung sind alle Masken neu zu erzeugen.

```sh
g++ -std=c++17 -O3 check2.cpp -o check2
./check2 roots > masks
```

Der Aufruf setzt die vollständige Liste voraus. Die Ausgabe für die weitere Suche darf erst nach erfolgreichem Abschluss benutzt werden.

## Begründung

Wähle einen gesättigten Punkt x mit maximalem K. Sein Link lässt sich auf einen der 23 Vertreter abbilden. Für diesen Vertreter bestimmt jede zugehörige Startzeile eine Bahn von möglichen zweiten Zentren y unter den Automorphismen des Vertreters. Von mindestens elf abgedeckten Positionen muss mindestens eine gesättigt sein. Wähle die erste Zeile in Dateireihenfolge, deren Bahn eine gesättigte Position enthält. In jeder früheren Bahn desselben Vertreters sind alle Punkte ungesättigt, haben also Grad höchstens 19.

Sei q die vom Prüfer ermittelte Umbenennung von den Koordinaten der gewählten Zeile auf den Vertreter. Punkt 16 der Zeile steht für y. Um y auf die gewünschte gesättigte Position abzubilden, kann man an q einen Automorphismus a des Vertreters anschließen. Die Vereinigung C der früheren Bahnen ist unter jedem solchen a unverändert. Ihre Positionen in den Koordinaten der Zeile sind deshalb genau

    (a ∘ q)⁻¹(C) = q⁻¹(a⁻¹(C)) = q⁻¹(C).

Die Maske enthält für jede Position j aus dieser Urbildmenge das Bit 2ʲ. Der Prüfer berechnet die Maske vor Hinzunahme der aktuellen Bahn zur Vereinigung C. Die Positionen 16 und 15 fehlen, weil die aktuelle Bahn von den früheren disjunkt ist und 15 als einziger ausgelassener Punkt des Paars xy im Link von x kein Blatt sein kann. Eine Ausgabe enthält daher nur Bits 0 bis 14. Andere Positionen der aktuellen Bahn dürfen gesättigt sein.

Es reicht, in der Suche für weitere gesättigte Zentren alle markierten Positionen zu überspringen. Wörter mit markierten Punkten sind weiterhin grundsätzlich zulässig. Da der Beweis die erste passende Bahn auswählt, muss keine spätere Zeile denselben Fall erneut abdecken.
