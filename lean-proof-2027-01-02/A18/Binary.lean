import A18.Hamming
import A18.Lower

/-! Equivalence with binary words indexed by the 18 coordinates. -/
namespace A18

abbrev BinaryWord := Fin 18 → Bool

def BinaryCode (C : List BinaryWord) : Prop :=
  C.Nodup ∧ (∀ w ∈ C, (List.finRange 18).countP w = 5) ∧
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
    6 ≤ (List.finRange 18).countP (fun i => a i != b i)

def toMask (w : BinaryWord) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

def fromMask (x : Nat) : BinaryWord := fun i => x.testBit i.val

theorem toMask_lt (w : BinaryWord) : toMask w < 262144 := by
  have h := (BitVec.ofBoolListLE (List.ofFn w)).isLt
  simpa only [List.length_ofFn] using h

theorem fromMask_toMask (w : BinaryWord) : fromMask (toMask w) = w := by
  funext i
  simp only [toMask, fromMask, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

theorem toMask_fromMask {x : Nat} (hx : x < 262144) : toMask (fromMask x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 18
  · exact congrFun (fromMask_toMask (fromMask x)) ⟨i, hi⟩
  · have h : 262144 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (toMask_lt _) h),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx h)]

theorem toMask_eq {a b : BinaryWord} : toMask a = toMask b ↔ a = b := by
  constructor
  · intro h
    simpa only [fromMask_toMask] using congrArg fromMask h
  · exact congrArg toMask

private theorem indices : points = (List.finRange 18).map Fin.val := by decide +kernel

theorem weight_toMask (a : BinaryWord) : weight (toMask a) = (List.finRange 18).countP a := by
  rw [weight, indices, List.countP_map]
  change (List.finRange 18).countP (fromMask (toMask a)) = _
  rw [fromMask_toMask]

theorem hamming_toMask (a b : BinaryWord) :
    hamming (toMask a) (toMask b) = (List.finRange 18).countP (fun i => a i != b i) := by
  rw [hamming, indices, List.countP_map]
  change (List.finRange 18).countP (fun i => fromMask (toMask a) i != fromMask (toMask b) i) = _
  rw [fromMask_toMask, fromMask_toMask]

example : fromMask (toMask (fromMask 31)) = fromMask 31 := fromMask_toMask _
example : (List.finRange 18).countP (fun i => fromMask 31 i != fromMask 227 i) = 6 := by
  decide +kernel

theorem valid_map_iff (C : List BinaryWord) : Valid (C.map toMask) ↔ BinaryCode C := by
  rw [valid_iff_hamming]
  simp [HammingCode, BinaryCode, List.Nodup, List.pairwise_map, ne_eq, toMask_eq,
    toMask_lt, weight_toMask, hamming_toMask]

theorem binary_of_valid {C : Code} (h : Valid C) : BinaryCode (C.map fromMask) := by
  apply (valid_map_iff _).mp
  have he : (C.map fromMask).map toMask = C := by
    rw [List.map_map]
    refine Eq.trans ?_ (List.map_id C)
    exact List.map_congr_left fun w hw => toMask_fromMask (h.1 w hw).1
  rwa [he]

/-- Every length attainable in either formulation is attainable in the other. -/
theorem binary_size_iff (k : Nat) :
    (∃ B : List BinaryWord, BinaryCode B ∧ B.length = k) ↔
    (∃ C : Code, Valid C ∧ C.length = k) := by
  constructor
  · rintro ⟨B, h, rfl⟩
    exact ⟨B.map toMask, (valid_map_iff B).mpr h, List.length_map _⟩
  · rintro ⟨C, h, rfl⟩
    exact ⟨C.map fromMask, binary_of_valid h, List.length_map _⟩

theorem binary_lower : ∃ B : List BinaryWord, BinaryCode B ∧ B.length = 69 :=
  (binary_size_iff 69).mpr lower

#print axioms binary_size_iff
#print axioms binary_lower
end A18
