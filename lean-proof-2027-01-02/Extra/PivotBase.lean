import A18.Universes

/-!
Each coordinate takes one column of 256 bits. Row i of these columns
describes the support of candidate i. A leaf records up to k-1 pairs
of coordinates. Each pair can be used by at most one chosen block.

All branch and leaf records are read low bits first. A leaf has a zero
low nibble and starts its pair list at bit 8. Each pair uses two nibbles.
A branch uses four increasing nibbles and a 24-bit skip count. Its two
subtrees start at bit 40 and at bit 40 plus the skip count. The proof
of soundness never needs offsets, padding or tree shapes to be trusted.
-/
namespace BitCheck
def col (C i : Nat) := Nat.shiftRight C (Nat.mul 256 i)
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

def check (C : Nat) (f : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
  (fun _ _ _ => false)
  (fun _ recu k v proof =>
   let a := Nat.mod proof 16
   bif Nat.beq k 0 then false
   else bif Nat.beq a 0 then
    Nat.beq (Nat.land v (colors C (Nat.sub k 1) (Nat.shiftRight proof 8))) v
   else
    let b := Nat.mod (Nat.shiftRight proof 4) 16
    let c := Nat.mod (Nat.shiftRight proof 8) 16
    let d := Nat.mod (Nat.shiftRight proof 12) 16
    let skip := Nat.mod (Nat.shiftRight proof 16) 16777216
    decide (a < b) && decide (b < c) && decide (c < d) &&
    recu (Nat.sub k 1) (minus v (many C a b c d)) (Nat.shiftRight proof 40) &&
    recu k (minus v (every C a b c d)) (Nat.shiftRight proof (Nat.add 40 skip))) f

inductive Dead (C : Nat) : Nat → Nat → Prop
  | eval {k v : Nat} (f code : Nat) (he : check C f k v code = true) : Dead C k v
  | branch {k v : Nat} (a b c d : Nat) (h : 0 < k ∧ a < b ∧ b < c ∧ c < d ∧ d < 16)
      (yes : Dead C (k-1) (minus v (many C a b c d)))
      (no : Dead C k (minus v (every C a b c d))) : Dead C k v

def good (C U : Nat) (V : List Nat) : Bool :=
  V.zipIdx.all fun e => U.testBit e.2 && (List.range 16).all
    fun j => (col C j).testBit e.2 == e.1.testBit j
end BitCheck
