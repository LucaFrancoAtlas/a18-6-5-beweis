import Std
/- Concrete witness against the stronger LOCAL conjecture a <= 2.
   No assertion about a global family with 133 blocks. -/
namespace Sharp28
def blocks : List Nat := [16777231, 16777456, 16781056, 16838656, 17760256, 32505856, 34668816, 35787264, 38019073, 42467362, 33571908, 33589384, 541201, 1212449, 8394817, 2163841, 147842, 8683780, 4198696, 2629952, 267282, 4292674, 4327444, 74276, 1577092, 1311304, 8528904, 2377760]
def points := List.range 26
def contains (m i : Nat) := m.testBit i
def degree (i : Nat) := (blocks.filter (fun m => contains m i)).length
def full := points.filter (fun i => degree i == 6)
def count : Nat := (full.flatMap fun i => full.filter fun j =>
  i < j && blocks.all (fun m => !(contains m i && contains m j))).length
def linear : List Nat → Bool
  | [] => true
  | m :: ms => m < 2 ^ 26 && (points.filter (contains m)).length == 5 &&
    ms.all (fun b => (points.filter (contains (m &&& b))).length ≤ 1) && linear ms
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem witness : blocks.length = 28 ∧ linear blocks = true ∧ count = 3 := by
  decide +kernel
#print axioms Sharp28.witness
end Sharp28