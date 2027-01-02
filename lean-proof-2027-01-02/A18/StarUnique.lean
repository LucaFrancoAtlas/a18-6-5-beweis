import A18.StarLift
import A18.ClassInvariant

/-! The three stars are distinct even up to relabelling.
We use the same invariant as for the 82 classes. -/
namespace A18.StarTypes
open ClassCheck Witness

theorem rep_data : ∀ R ∈ reps, Packing R ∧ R.length = 4 ∧
    ∀ w ∈ R, w.testBit 0 = true := by
  have hc : ∀ R ∈ reps, R.all blockOK = true ∧ pairOK R = true ∧
      R.length = 4 ∧ ∀ w ∈ R, w.testBit 0 = true := by decide +kernel
  intro R hR
  obtain ⟨hb,hp,hl,h0⟩ := hc R hR
  exact ⟨⟨fun w hw => block_sound (List.all_eq_true.mp hb w hw), pair_sound hp⟩,hl,h0⟩

theorem rep_values : reps.map fingerprint = [233098,296352,230434] := by decide +kernel

theorem rep_distinct : ∀ R ∈ reps, ∀ T ∈ reps,
    fingerprint R = fingerprint T → R = T := by decide +kernel

theorem index_invariant {S R : Code} {p : List Nat} (h : Packing S)
    (hp : Reindex p) (hr : (strip S p).Perm R) : fingerprint S = fingerprint R := by
  apply invariant (s := fun w => pack w p) hr hp.2
  intro a ha b _
  apply touch_pack hp.1
  rcases List.mem_append.mp ha with ha | ha
  · have hb : common.all (fun w => decide (w < 65536)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hb a ha)
  · exact (h.1 _ ha).1

/-- Both existence and uniqueness of the target row, including arbitrary
permutations of the four blocks. The point permutation need not be unique. -/
theorem star_unique {S : Code} (h : Packing S) (hl : S.length = 4)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) :
    ∃ R ∈ reps, (∃ p, Reindex p ∧ p.head? = some 0 ∧ (strip S p).Perm R) ∧
      ∀ T ∈ reps, ∀ q, Reindex q → (strip S q).Perm T → T = R := by
  obtain ⟨p,hp,hz,R,hR,hr⟩ := star_rep h hl h0
  refine ⟨R,hR,⟨p,hp,hz,hr⟩,?_⟩
  intro T hT q hq ht
  exact rep_distinct T hT R hR ((index_invariant h hq ht).symm.trans (index_invariant h hp hr))

/-- For *any* admissible input family, two valid maps to the class list
must agree on their target. Existence for all families is a separate task. -/
theorem class_target_unique {F R T : Code} {p q : List Nat} (h : Family F)
    (hp : Reindex p) (hR : R ∈ classes) (hr : (strip F p).Perm R)
    (hq : Reindex q) (hT : T ∈ classes) (ht : (strip F q).Perm T) : R = T :=
  fingerprint_injective hR hT
    ((index_invariant h.2 hp hr).symm.trans (index_invariant h.2 hq ht))

#print axioms class_target_unique
#print axioms rep_data
#print axioms star_unique
end A18.StarTypes
