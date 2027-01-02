import A18.Tamper
import A18.Deletion
import A18.StarLift

namespace A18
open Audit

/-- All 4-block stars are handled by structural arguments. -/
theorem stars_proved : StarObligation := by
  intro S hs
  obtain ⟨hp,hl,h0⟩ := enumerated_star hs
  exact StarTypes.star_rep hp hl h0

theorem classify_from_anchors {a : List WitnessRow} (ha : anchorsOK a = true) :
    Classification := classify_of stars_proved (anchors_sound ha)

/-- Two explicit Boolean goals remain. A compiler log is not a proof of either one. -/
theorem upper_from_checks {a : List WitnessRow} {b : List Batch}
    (ha : anchorsOK a = true) (hb : batchesOK b = true)
    (C : List BinaryWord) (h : BinaryCode C) : C.length ≤ 69 :=
  (maximum_of (classify_from_anchors ha) (covered_of (batches_sound hb))).2 C h

theorem maximum_from_checks {a : List WitnessRow} {b : List Batch}
    (ha : anchorsOK a = true) (hb : batchesOK b = true) : Maximum 69 :=
  ⟨binary_lower,upper_from_checks ha hb⟩

#print axioms stars_proved
#check upper_from_checks
#print axioms upper_from_checks
#check maximum_from_checks
#print axioms maximum_from_checks
end A18
