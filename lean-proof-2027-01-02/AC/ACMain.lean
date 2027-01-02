import Full0
import Full1
import Full2
import Bind
import ACBridge
import A18.Number

/-! Composition of the three checked search trees with the index and
the structural reduction to an arbitrary marked first link. -/
namespace AC
open A18

theorem anchors_complete : AnchorObligation := by
  refine anchors_of_roots (fetch := fetch) fetch_rep ?_
  intro R hR
  change R ∈ [Z0.R,Z1.R,Z2.R] at hR
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact ⟨Z0.C,Z0.U,Z0.sound_table,Z0.valid⟩
  · exact ⟨Z1.C,Z1.U,Z1.sound_table,Z1.valid⟩
  · exact ⟨Z2.C,Z2.U,Z2.sound_table,Z2.valid⟩

#print axioms anchors_complete
end AC

namespace A18

/-- Every admissible first family can be relabelled to a listed row. -/
theorem classification_complete : Classification :=
  classify_of stars_proved AC.anchors_complete

/-- In particular, at most twenty words can contain a given point. -/
theorem point_bound_complete {C : Code} (h : Valid C) :
    ∀ x ∈ points, degree C x ≤ 20 := degree_le20 classification_complete h

/-- An arbitrary 70-word code would yield a listed first row, a compatible
partner and 35 residual words. No search hypothesis occurs here. -/
theorem reduction_complete {C : Code} (h : Valid C) (hl : C.length = 70) :
    ∃ F ∈ classes, ∃ G S, Partners F G ∧ Residual F G S := by
  obtain ⟨F,G,S,hF,hG,hS⟩ := reduce70 h hl (point_bound_complete h)
  obtain ⟨p,R,hp,hR,hr⟩ := classification_complete F hF
  exact ⟨R,hR,strip G p,strip S p,transport hp hr hG hS⟩

/-- The remaining premise concerns only the second links. -/
theorem upper_from_partners (hg : PartnerObligation)
    (B : List BinaryWord) (hB : BinaryCode B) : B.length ≤ 69 :=
  (maximum_of classification_complete (covered_of hg)).2 B hB

theorem value_from_partners (hg : PartnerObligation) : A_18_6_5 = 69 :=
  (value_iff _).mpr (maximum_of classification_complete (covered_of hg))

theorem value_from_batches {b : List Audit.Batch} (hb : Audit.batchesOK b = true) :
    A_18_6_5 = 69 := value_from_partners (Audit.batches_sound hb)

#check classification_complete
#print axioms classification_complete
#print axioms point_bound_complete
#check reduction_complete
#print axioms reduction_complete
#check upper_from_partners
#print axioms upper_from_partners
#check value_from_partners
#print axioms value_from_partners
#check value_from_batches
#print axioms value_from_batches
end A18
