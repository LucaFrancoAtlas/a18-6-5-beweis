import Lean

-- Each pair (e,h) records core edges and core vertices in one point link.
def edgeSum (xs : List (Nat × Nat)) := (xs.map Prod.fst).sum
def coreSum (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum

theorem small_scores (xs : List (Nat × Nat))
    (small : ∀ p ∈ xs, 2*p.1 ≤ p.2 + 4) :
    2 * edgeSum xs ≤ coreSum xs + 4 * xs.length := by
  induction xs with
  | nil => simp [edgeSum, coreSum]
  | cons a t ih =>
    have ha := small a (by simp)
    have ht := ih (fun p hp => small p (by simp [hp]))
    simp only [edgeSum, coreSum, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
    omega

-- Conditional double counting. The geometric incidence identities are hypotheses.
theorem anchor71 (xs : List (Nat × Nat)) (n0 n1 n2 n3 D : Nat)
    (points : xs.length = 18)
    (free : n0+n1+n2+n3 = 96)
    (ends : coreSum xs = 2*D)
    (incidences : n1+2*n2+3*n3 = D + 3*45)
    (wedges : edgeSum xs = n2 + 3*n3) :
    (2*edgeSum xs = coreSum xs + 78 + 2*(n0+n3)) ∧
    (∃ p ∈ xs, p.2 + 5 ≤ 2*p.1) := by
  constructor
  · omega
  · apply Classical.byContradiction
    intro hn
    have low : ∀ p ∈ xs, 2*p.1 ≤ p.2 + 4 := by
      intro p hp
      have hh : ¬ (p.2 + 5 ≤ 2*p.1) := fun h => hn ⟨p,hp,h⟩
      omega
    have upper := small_scores xs low
    omega
#print axioms anchor71
