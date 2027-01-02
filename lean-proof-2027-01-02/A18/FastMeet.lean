import A18.Basic

/-! A constant number of natural-number operations for the overlap test. -/
namespace A18
open GroupBound

def clearBit (x : Nat) : Nat := x &&& (x - 1)

def lowCount (n x : Nat) : Nat :=
  (List.range n).countP (x.testBit ·)

private theorem next (n x : Nat) :
    lowCount (n+1) x = lowCount n (x/2) + x % 2 := by
  unfold lowCount
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  simp only [Function.comp_def, Nat.testBit_succ, Nat.testBit_zero]
  split <;> simp_all <;> omega

/-- Clearing the lowest 1 decreases the number of 1s by one, saturating at zero. -/
theorem lowCount_clear (n x : Nat) : lowCount n (clearBit x) = lowCount n x - 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [next, next]
    have h : clearBit x % 2 = 0 := by
      rw [Nat.mod_two_eq_zero_iff_testBit_zero]
      simp only [clearBit, Nat.testBit_zero]
      simp
      omega
    rw [h, Nat.add_zero]
    by_cases hodd : x % 2 = 1
    · have he : clearBit x / 2 = x / 2 := by
        unfold clearBit
        rw [Nat.and_div_two, show (x - 1) / 2 = x / 2 by omega, Nat.and_self]
      rw [he, hodd]; omega
    · have he : clearBit x / 2 = clearBit (x / 2) := by
        unfold clearBit
        rw [Nat.and_div_two, show (x - 1) / 2 = x / 2 - 1 by omega]
      rw [he, ih, show x%2 = 0 by omega, Nat.add_zero]

theorem lowCount_zero {n x : Nat} (h : x < 2 ^ n) : lowCount n x = 0 ↔ x = 0 := by
  constructor
  · intro hm
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have hb := List.countP_eq_zero.mp hm i (List.mem_range.mpr hi)
      simpa using hb
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]
      simp
  · rintro rfl
    simp [lowCount]

theorem clearBit_le (x : Nat) : clearBit x ≤ x := Nat.and_le_left

def clearBits : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => clearBit (clearBits k x)

theorem lowCount_clearBits (n k x : Nat) :
    lowCount n (clearBits k x) = lowCount n x - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clearBits, lowCount_clear, ih]
    omega

theorem clearBits_le (k x : Nat) : clearBits k x ≤ x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (clearBit_le _) ih

/-- Count a bounded number of common bits. Extra high bits are discarded just as in meet. -/
def fastMeet (k a b : Nat) : Bool := clearBits k ((a &&& b) % 262144) == 0

theorem fastMeet_eq (k a b : Nat) : fastMeet k a b = decide (meet a b ≤ k) := by
  let x := (a &&& b) % 262144
  have hx : x < 2^18 := Nat.mod_lt _ (by decide : 0 < 262144)
  have hc : clearBits k x < 2^18 := Nat.lt_of_le_of_lt (clearBits_le _ _) hx
  have hm : lowCount 18 x = meet a b := by
    refine List.countP_congr ?_
    intro i hi
    have hi' := List.mem_range.mp hi
    change (((a &&& b) % 2^18).testBit i = true ↔ (a &&& b).testBit i = true)
    rw [Nat.testBit_mod_two_pow]
    simp [hi']
  apply Bool.eq_iff_iff.mpr
  change (clearBits k x == 0) = true ↔ decide (meet a b ≤ k) = true
  rw [beq_iff_eq, decide_eq_true_eq, ← lowCount_zero hc, lowCount_clearBits, hm]
  omega

def fastOne (a b : Nat) : Bool := clearBit ((a &&& b) % 262144) == 0

theorem fastOne_eq (a b : Nat) : fastOne a b = decide (meet a b ≤ 1) :=
  fastMeet_eq 1 a b

def fastOK (a b : Nat) : Bool := clearBit (clearBit ((a &&& b) % 262144)) == 0

theorem fastOK_eq (a b : Nat) : fastOK a b = ok a b :=
  fastMeet_eq 2 a b

example : fastOne 31 227 = false := by decide +kernel
example : fastOne 31 1 = true := by decide +kernel
example : fastMeet 5 31 31 = true := by decide +kernel
example : fastMeet 4 31 31 = false := by decide +kernel
example : fastOK 31 227 = true := by decide +kernel
example : fastOK 31 7 = false := by decide +kernel

#print axioms fastOK_eq
end A18
