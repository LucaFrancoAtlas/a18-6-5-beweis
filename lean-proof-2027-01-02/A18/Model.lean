import A18.Basic

namespace A18
open GroupBound

def Block (w : Nat) : Prop :=
  w < 65536 ∧ meet w w = 4 ∧ ∀ i ∈ List.range 5, meet w (7 <<< (3*i)) ≤ 1

def Packing (F : Code) : Prop :=
  (∀ w ∈ F, Block w) ∧ F.Pairwise (fun a b => meet a b ≤ 1)

def Family (F : Code) : Prop := F.length = 15 ∧ Packing F

def Partners (F G : Code) : Prop :=
  Family G ∧ ∀ g ∈ G, ∀ f ∈ F, ok g f = true

def common : Code := (List.range 5).map fun i => 7 <<< (3*i)

/-- The centres have been removed from the fixed words.
They do not affect intersections with residual words. -/
def Residual (F G S : Code) : Prop :=
  S.length = 35 ∧ S.Pairwise (fun a b => ok a b = true) ∧
  ∀ s ∈ S, s < 65536 ∧ meet s s = 5 ∧
    (∀ f ∈ common ++ F, ok s f = true) ∧ (∀ g ∈ G, ok s g = true)
end A18
