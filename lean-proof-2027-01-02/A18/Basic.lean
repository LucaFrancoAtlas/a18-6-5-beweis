namespace GroupBound

/-- Number of common points of two words given as 18-bit masks. -/
def meet (a b : Nat) : Nat :=
  (List.range 18).countP fun i => (a &&& b).testBit i

/-- Two words may occur in the same code iff they share at most two points. -/
def ok (a b : Nat) : Bool := meet a b ≤ 2

end GroupBound

namespace A18
open GroupBound
abbrev Code := List Nat
def Valid (C : Code) : Prop :=
  (∀ w ∈ C, w < 262144 ∧ meet w w = 5) ∧ C.Pairwise (fun a b => ok a b = true)
def link (C : Code) (x : Nat) := C.filter fun w => w.testBit x
def degree (C : Code) (x : Nat) := (link C x).length
def co (C : Code) (x y : Nat) := degree (link C x) y
def points := List.range 18
def rest (C : Code) (x : Nat) := C.filter fun w => !w.testBit x
end A18
