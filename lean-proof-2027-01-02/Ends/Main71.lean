import ACMain
import Count71

namespace A18
theorem binary_at_most71 (B : List BinaryWord) (hB : BinaryCode B) :
    B.length ≤ 71 := binary_upper71 classification_complete B hB

theorem upper_numeric : A_18_6_5 ≤ 71 := by
  obtain ⟨B,hb,hl⟩ := maximum_spec.1
  exact hl ▸ binary_at_most71 B hb

theorem range_numeric : 69 ≤ A_18_6_5 ∧ A_18_6_5 ≤ 71 :=
  ⟨lower_numeric,upper_numeric⟩

#check binary_at_most71
#print axioms binary_at_most71
#check range_numeric
#print axioms range_numeric
#print axioms not_68
end A18
