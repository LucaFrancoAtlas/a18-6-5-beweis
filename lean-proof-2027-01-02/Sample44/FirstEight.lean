import PC44Part00000

namespace PC44
open A18

theorem eight_distinct : rowsPart00000.Nodup ∧ rowsPart00000.length = 8 := by
  decide +kernel

theorem first_eight (G : Code) (h : G ∈ rowsPart00000) :
    Partners F G ∧ ∀ S, ¬ Residual F G S := by
  refine ⟨?_,fun S => (verifiedPart00000 G h).exclude S⟩
  simp only [rowsPart00000,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact partner0
  · exact partner1
  · exact partner2
  · exact partner3
  · exact partner4
  · exact partner5
  · exact partner6
  · exact partner7

#check first_eight
#print axioms first_eight
#print axioms eight_distinct
#print axioms pick_certPart00000
end PC44
