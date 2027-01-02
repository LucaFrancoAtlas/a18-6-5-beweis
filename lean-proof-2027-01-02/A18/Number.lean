import A18.Result

namespace A18
open GroupBound Incidence Audit

/-- Auxiliary bound sufficient for existence of the maximum. No search data. -/
theorem binary_le75 (B : List BinaryWord) (hB : BinaryCode B) : B.length ≤ 75 := by
  let C := B.map toMask
  have h : Valid C := (valid_map_iff B).mpr hB
  have H := Incidence.capacity (degree C) points (fun _ => false) 18 21
    List.nodup_range (fun x hx _ => by simpa using degree_le21 h (co_le5 h) hx)
  have hc : points.countP (fun _ => false) = 0 := by decide
  rw [sum5 (C := C) (fun w hw => (h.1 w hw).2),hc, if_neg (by decide : 18 ∉ points),
      show points.length = 18 by rfl,show C.length = B.length from List.length_map _] at H
  omega

private theorem greatest_bounded (P : Nat → Prop) (h0 : P 0) (n : Nat) :
    ∃ k, P k ∧ k ≤ n ∧ ∀ j, P j → j ≤ n → j ≤ k := by
  induction n with
  | zero => exact ⟨0,h0,Nat.le_refl _,fun _ _ h => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,Nat.le_refl _,fun _ _ hj => hj⟩
    · obtain ⟨k,hk,hkn,hmax⟩ := ih
      refine ⟨k,hk,by omega,?_⟩
      intro j hj hjn
      have hh : j ≠ n+1 := by rintro rfl; contradiction
      exact hmax j hj (by omega)

example : ∃ k, (k = 0 ∨ k = 2) ∧ k ≤ 3 ∧ ∀ j, (j = 0 ∨ j = 2) → j ≤ 3 → j ≤ k :=
  greatest_bounded (fun k => k = 0 ∨ k = 2) (Or.inl rfl) 3

theorem maximum_exists : ∃ k, Maximum k := by
  let P := fun k => ∃ C : List BinaryWord, BinaryCode C ∧ C.length = k
  have h0 : P 0 := ⟨[], by simp [BinaryCode],rfl⟩
  obtain ⟨k,hk,_,hu⟩ := greatest_bounded P h0 75
  exact ⟨k,hk,fun B hb => hu B.length ⟨B,hb,rfl⟩ (binary_le75 _ hb)⟩

/-- The maximum is defined independently of the claims about 69. -/
noncomputable def A_18_6_5 := Classical.choose maximum_exists

theorem maximum_spec : Maximum A_18_6_5 := Classical.choose_spec maximum_exists

theorem value_iff (m : Nat) : A_18_6_5 = m ↔ Maximum m := by
  constructor
  · rintro rfl
    exact maximum_spec
  · intro hm
    obtain ⟨B,hb,hl⟩ := maximum_spec.1
    obtain ⟨D,hd,hl'⟩ := hm.1
    have hu := maximum_spec.2 _ hd
    have hv := hm.2 _ hb
    omega

theorem lower_numeric : 69 ≤ A_18_6_5 := by
  obtain ⟨B,hb,hl⟩ := binary_lower
  exact hl ▸ maximum_spec.2 _ hb

theorem not_68 : A_18_6_5 ≠ 68 := fun h => not_maximum_68 ((value_iff _).mp h)

/-- Conditional equality. Both evaluation obligations occur in the type. -/
theorem value_from_checks {a : List WitnessRow} {b : List Batch}
    (ha : anchorsOK a = true) (hb : batchesOK b = true) : A_18_6_5 = 69 :=
  (value_iff _).mpr (maximum_from_checks ha hb)

#print axioms maximum_spec
#print axioms lower_numeric
#print axioms not_68
#check value_from_checks
#print axioms value_from_checks
end A18
