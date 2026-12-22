import Lean
namespace Pilot23
-- (degree of a non-hole point, pair degree with the hole)
abbrev Row := Nat × Nat
def mass (xs : List Row) := (xs.map Prod.fst).sum
def contacts (xs : List Row) := (xs.map Prod.snd).sum
def Valid (x : Row) : Prop :=
  x.1 ≤ 20 ∧ x.2 ≤ 5 ∧ (x.1 = 20 → x.2 = 0)

-- Sixteen positive pair degrees, at most one below five, sum 80.
theorem hole_zero (otherSum h : Nat) (inc : otherSum + h = 80)
    (maxK : h ≠ 0 → otherSum ≥ 15*5 + 1)
    (one : h < 5 → otherSum = 16*5) : h = 0 := by
  by_cases e : h = 0
  · exact e
  · have := maxK e
    have := one (by omega)
    omega

theorem budget (xs : List Row) (v : ∀ x ∈ xs, Valid x) :
    5 * mass xs + contacts xs ≤ 100 * xs.length := by
  induction xs with
  | nil => simp [mass, contacts]
  | cons a t ih =>
    obtain ⟨h,k,l⟩ := v a (by simp)
    have ht := ih (fun x hx => v x (by simp [hx]))
    simp only [mass, contacts, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
    by_cases q : a.1 = 20
    · have := l q
      omega
    · omega

theorem exclude (xs : List Row) (d : Nat)
    (n : xs.length = 17) (cap : d ≤ 20)
    (total : mass xs + d = 350) (pairs : contacts xs = 4*d)
    (v : ∀ x ∈ xs, Valid x) : False := by
  have b := budget xs v
  rw [n] at b
  omega
#print axioms hole_zero
#print axioms exclude
end Pilot23

