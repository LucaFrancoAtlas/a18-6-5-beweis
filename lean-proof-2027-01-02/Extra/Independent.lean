import Degree
import Pivot0
import PivotOne
import Pivot2
import PivotSound

/-! No execution outside the kernel is needed for these results.
The pair-colouring trees refute a twelfth extension block for each
star. Search soundness then makes the reduction to three empty
enumerations unconditional. -/
namespace A18.Independent
open Witness BitCheck

theorem star_closed {R : Code} (h : R ∈ reps) :
    ∀ T : Code, T.length = 12 → T.Pairwise Search.compatible → T ⊆ prolong R → False := by
  change R ∈ [S0.R,S1.R,S2.R] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact excluded S0.checked S0.sound_table
  · exact excluded S1.checked S1.sound_table
  · exact excluded S2.checked S2.sound_table

theorem three_checks : Degree.checkThree = true := by
  apply List.all_eq_true.mpr
  intro R hR
  apply List.isEmpty_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro T ht
  have hn : (prolong R).Nodup := (prolong_sorted R).imp (fun h => Nat.ne_of_lt h)
  obtain ⟨hl,hp,hs⟩ := enumerate_sound hn ht
  exact star_closed hR T hl hp hs

theorem degree_le20 {C : Code} (h : Valid C) :
    ∀ x ∈ points, degree C x ≤ 20 := Degree.degree_le20 three_checks h

theorem point_upper {C : Code} (h : Valid C) : C.length ≤ 72 := by
  have hb := Incidence.capacity (degree C) points (fun _ => false) 18 20
    List.nodup_range (fun x hx _ => degree_le20 h _ hx)
  rw [Incidence.sum5 (C := C) (fun w hw => (h.1 w hw).2),
    show points.length = 18 by rfl, show points.countP (fun _ => false) = 0 by decide,
    if_neg (by decide : 18 ∉ points)] at hb
  omega

theorem binary_upper72 (B : List BinaryWord) (h : BinaryCode B) : B.length ≤ 72 := by
  have hb := point_upper ((valid_map_iff B).mpr h)
  rwa [List.length_map] at hb

/-- All the way from a hypothetical length-70 binary code to a pair of
fifteen-block links and an admissible residual set of thirty-five words. -/
theorem binary_reduction (B : List BinaryWord) (h : BinaryCode B) (hl : B.length = 70) :
    ∃ F G S, Family F ∧ Partners F G ∧ Residual F G S := by
  have hc := (valid_map_iff B).mpr h
  exact reduce70 hc ((List.length_map _).trans hl) (degree_le20 hc)

#print axioms three_checks
#check degree_le20
#print axioms degree_le20
#check binary_upper72
#print axioms binary_upper72
#check binary_reduction
#print axioms binary_reduction
end A18.Independent
