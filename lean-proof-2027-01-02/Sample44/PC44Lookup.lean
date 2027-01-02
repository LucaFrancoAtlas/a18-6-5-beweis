import PC44Base

namespace PC44
open A18 GroupBound
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The fallback is a checked row. Only a single small chunk is scanned. -/
def withinChunk (xs : List Code) (d : Code) (i : Nat) : Code :=
  xs[i]?.getD d

theorem within_ok {xs : List Code} {d : Code} (h : Verified F xs)
    (hd : Certified F d) (i : Nat) : Certified F (withinChunk xs d i) := by
  unfold withinChunk
  cases he : xs[i]? with
  | none => exact hd
  | some g => exact h _ (List.mem_of_getElem? he)

/-- A split may change which checked row is picked. The tree independently
checks that the row is a permutation of the branch being certified. -/
def dispatch (n : Nat) (left right : Nat → Code) (i : Nat) : Code :=
  if Nat.blt i n then left i else right (Nat.sub i n)

theorem dispatch_ok (n : Nat) {left right : Nat → Code}
    (hl : ∀ i, Certified F (left i)) (hr : ∀ i, Certified F (right i)) (i : Nat) :
    Certified F (dispatch n left right i) := by
  unfold dispatch
  split
  · exact hl _
  · exact hr _
end PC44
