import A18.FastMeet

/-! Enumerate masks by whether the highest coordinate is set.
The recurrence visits masks of the requested weight in increasing order. -/
namespace A18
open GroupBound

def masks : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _ + 1 => []
  | n + 1, k + 1 => masks n (k+1) ++ (masks n k).map (· + 2^n)

example : masks 0 0 = [0] := by decide +kernel
example : masks 0 1 = [] := by decide +kernel
example : masks 4 2 = [3, 5, 6, 9, 10, 12] := by decide +kernel

theorem lowCount_step_lt {x n : Nat} (h : x < 2 ^ n) :
    lowCount (n+1) x = lowCount n x := by
  simp only [lowCount, List.range_succ, List.countP_append, List.countP_singleton,
    Nat.testBit_lt_two_pow h, Bool.false_eq_true, if_false, Nat.add_zero]

theorem lowCount_step_add {x n : Nat} (h : x < 2 ^ n) :
    lowCount (n+1) (x + 2^n) = lowCount n x + 1 := by
  have ht : (x + 2^n).testBit n = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by rw [Nat.pow_succ]; omega)
  simp only [lowCount, List.range_succ, List.countP_append, List.countP_singleton, ht, if_true]
  apply congrArg (· + 1)
  apply List.countP_congr
  intro i hi
  rw [Nat.add_comm x, Nat.testBit_two_pow_add_gt (List.mem_range.mp hi)]

theorem mem_masks (n k w : Nat) :
    w ∈ masks n k ↔ w < 2^n ∧ lowCount n w = k := by
  induction n generalizing k w with
  | zero =>
    cases k <;> simp [masks, lowCount] <;> omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [masks, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨Nat.pow_pos (by decide : 2 > 0),
          (lowCount_zero (Nat.pow_pos (by decide : 2 > 0))).mpr rfl⟩
      · rintro ⟨hl, hw⟩
        exact (lowCount_zero hl).mp hw
    | succ k =>
      rw [masks, List.mem_append, List.mem_map]
      simp only [ih]
      constructor
      · rintro (⟨h, hc⟩ | ⟨x, ⟨h, hc⟩, rfl⟩)
        · exact ⟨by rw [Nat.pow_succ]; omega, by rw [lowCount_step_lt h, hc]⟩
        · exact ⟨by rw [Nat.pow_succ]; omega, by rw [lowCount_step_add h, hc]⟩
      · rintro ⟨h, hc⟩
        rcases Nat.lt_or_ge w (2^n) with hl | hg
        · left
          exact ⟨hl, by rwa [lowCount_step_lt hl] at hc⟩
        · right
          have hm : w - 2^n < 2^n := by rw [Nat.pow_succ] at h; omega
          have hs := lowCount_step_add hm
          rw [Nat.sub_add_cancel hg, hc] at hs
          exact ⟨_, ⟨hm, by omega⟩, Nat.sub_add_cancel hg⟩

#print axioms mem_masks

theorem masks_sorted (n k : Nat) : (masks n k).Pairwise (· < ·) := by
  induction n generalizing k with
  | zero => cases k <;> simp [masks]
  | succ n ih =>
    cases k with
    | zero => simp [masks]
    | succ k =>
      rw [masks, List.pairwise_append, List.pairwise_map]
      refine ⟨ih _, (ih _).imp (fun a => Nat.add_lt_add_right a _), ?_⟩
      intro a ha b hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
      have hl := ((mem_masks _ _ _).mp ha).1
      omega

def fiveFast := masks 16 5

theorem fiveFast_iff {w : Nat} : w ∈ fiveFast ↔ w < 65536 ∧ meet w w = 5 := by
  have he (h : w < 65536) : meet w w = lowCount 16 w := by
    unfold meet
    rw [Nat.and_self]
    change lowCount 18 w = lowCount 16 w
    rw [lowCount_step_lt (n := 17) (x := w) (by omega), lowCount_step_lt (n := 16) h]
  rw [fiveFast, mem_masks]
  exact ⟨fun ⟨h, hc⟩ => ⟨h, by rwa [he h]⟩,
         fun ⟨h, hc⟩ => ⟨h, by rwa [← he h]⟩⟩

theorem fiveFast_mem {w : Nat} (h : w < 65536) (hw : meet w w = 5) : w ∈ fiveFast :=
  fiveFast_iff.mpr ⟨h,hw⟩

theorem fiveFast_sorted : fiveFast.Pairwise (· < ·) := masks_sorted _ _

private def maskCount : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => maskCount n (k+1) + maskCount n k

private theorem length_masks (n k : Nat) : (masks n k).length = maskCount n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [masks, List.length_append, List.length_map, ih, maskCount]

theorem fiveFast_length : fiveFast.length = 4368 := by
  rw [fiveFast, length_masks]
  decide +kernel

#print axioms fiveFast_iff
#print axioms fiveFast_length
end A18
