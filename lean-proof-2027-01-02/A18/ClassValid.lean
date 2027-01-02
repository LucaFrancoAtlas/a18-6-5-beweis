import A18.Model
import A18.FastMeet
import A18.Classes

namespace A18
open GroupBound
namespace ClassCheck

def blockOK (b : Nat) : Bool :=
  b < 65536 && fastMeet 4 b b && !fastMeet 3 b b &&
    common.all (fastOne b)

def pairOK : Code → Bool
  | [] => true
  | b :: bs => bs.all (fastOne b) && pairOK bs

def familyOK (F : Code) : Bool :=
  F.length == 15 && F.all blockOK && pairOK F

example : blockOK 585 = true := by decide +kernel
example : blockOK 584 = false := by decide +kernel
example : blockOK 15 = false := by decide +kernel
example : pairOK [585, 674] = true := by decide +kernel
example : pairOK [585, 585] = false := by decide +kernel

theorem block_sound {b : Nat} (h : blockOK b = true) : Block b := by
  simp only [blockOK, Bool.and_eq_true, Bool.not_eq_true', fastMeet_eq,
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, fastOne_eq] at h
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := h
  exact ⟨h0, by omega, fun i hi => h3 _ (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩

theorem pair_sound {F : Code} (h : pairOK F = true) :
    F.Pairwise (fun a b => meet a b ≤ 1) := by
  induction F with
  | nil => exact List.Pairwise.nil
  | cons b bs ih =>
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true, fastOne_eq,
      decide_eq_true_eq] at h
    exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

theorem family_sound {F : Code} (h : familyOK F = true) : Family F := by
  simp only [familyOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, fun b hb => block_sound (h.1.2 b hb), pair_sound h.2⟩

end ClassCheck

open ClassCheck
set_option maxHeartbeats 10000000 in
theorem classes_checked : classes.all familyOK = true := by decide +kernel

theorem classes_valid : ∀ F ∈ classes, Family F :=
  fun F h => family_sound (List.all_eq_true.mp classes_checked F h)

#print axioms classes_valid
end A18
