import ACMain
import PC02Full

namespace A18
def ClosedFor (F : Code) :=
  ∀ G, Partners F G → ∃ B, G.Perm B ∧ Certified F B

def Remainder := ∀ F ∈ classes, F ≠ Pilot02.F → ClosedFor F

theorem done02 : ClosedFor Pilot02.F := PC02Cover.closed

theorem covered_with_remainder (h : Remainder) : Covered := by
  intro F hf
  by_cases he : F = Pilot02.F
  · subst F
    exact done02
  · exact h F hf he

theorem upper_with_remainder (h : Remainder) (B : List BinaryWord) (hb : BinaryCode B) :
    B.length ≤ 69 :=
  (maximum_of classification_complete (covered_with_remainder h)).2 B hb

theorem value_with_remainder (h : Remainder) : A_18_6_5 = 69 :=
  (value_iff _).mpr ⟨binary_lower,upper_with_remainder h⟩

#print Remainder
#check done02
#print axioms done02
#check upper_with_remainder
#print axioms upper_with_remainder
#check value_with_remainder
#print axioms value_with_remainder
end A18
