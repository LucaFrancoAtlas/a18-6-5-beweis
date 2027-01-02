import A18.Universes

/-! Second-link search. Sixteen point columns have stride 320 bits.
At k = 0 the next two bytes are the lookup index. Otherwise a zero
low byte marks a colour cover. Any increasing quadruple, including
one starting at point zero, has a nonzero low byte. -/
namespace PC
def col (C i : Nat) := Nat.shiftRight C (Nat.mul 320 i)
def edge (C x : Nat) :=
  let a := Nat.mod x 16
  let b := Nat.mod (Nat.shiftRight x 4) 16
  bif Nat.beq a b then 0 else Nat.land (col C a) (col C b)

def colors (C : Nat) (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ recu code => Nat.lor (edge C code) (recu (Nat.shiftRight code 8))) k

def every (C a b c d : Nat) :=
  Nat.land (Nat.land (col C a) (col C b)) (Nat.land (col C c) (col C d))

def many (C a b c d : Nat) :=
  let p := col C a
  let q := col C b
  let r := col C c
  let s := col C d
  Nat.lor (Nat.lor (Nat.land p q) (Nat.land r s)) (Nat.land (Nat.lor p q) (Nat.lor r s))

def minus (v w : Nat) := Nat.xor v (Nat.land v w)

/-- The mask selected by a positive branch. -/
def quad (a b c d : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b))
          (Nat.lor (Nat.shiftLeft 1 c) (Nat.shiftLeft 1 d))

def check (C : Nat) (f : Nat) : Nat → Nat → Nat → List Nat → (Nat → List Nat) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → (Nat → List Nat) → Bool)
  (fun _ _ _ _ _ => false)
  (fun _ recu k v proof acc fetch =>
   let a := Nat.mod proof 16
   bif Nat.beq k 0 then decide (acc.Perm (fetch (Nat.mod proof 65536)))
   else bif Nat.beq (Nat.mod proof 256) 0 then
    Nat.beq (Nat.land v (colors C (Nat.sub k 1) (Nat.shiftRight proof 8))) v
   else
    let b := Nat.mod (Nat.shiftRight proof 4) 16
    let c := Nat.mod (Nat.shiftRight proof 8) 16
    let d := Nat.mod (Nat.shiftRight proof 12) 16
    let skip := Nat.mod (Nat.shiftRight proof 16) 16777216
    decide (a < b) && decide (b < c) && decide (c < d) &&
    recu (Nat.sub k 1) (minus v (many C a b c d)) (Nat.shiftRight proof 40)
      (quad a b c d :: acc) fetch &&
    recu k (minus v (every C a b c d)) (Nat.shiftRight proof (Nat.add 40 skip))
      acc fetch) f

inductive Covered (C : Nat) (fetch : Nat → List Nat) : Nat → Nat → List Nat → Prop
  | eval {k v : Nat} {acc : List Nat} (f code : Nat)
      (he : check C f k v code acc fetch = true) : Covered C fetch k v acc
  | branch {k v : Nat} {acc : List Nat} (a b c d : Nat)
      (h : 0 < k ∧ a < b ∧ b < c ∧ c < d ∧ d < 16)
      (yes : Covered C fetch (k-1) (minus v (many C a b c d)) (quad a b c d :: acc))
      (no : Covered C fetch k (minus v (every C a b c d)) acc) : Covered C fetch k v acc

def good (C U : Nat) (V : List Nat) : Bool :=
  V.zipIdx.all fun e => U.testBit e.2 && (List.range 16).all
    fun j => (col C j).testBit e.2 == e.1.testBit j
end PC
