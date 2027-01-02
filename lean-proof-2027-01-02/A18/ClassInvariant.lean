import A18.ClassValid
import A18.Projection

/-! A separating invariant for the 82 marked families.

For a block x and a distinguished triple t count the blocks intersecting
both. Sum those counts over the five triples with weight 3 if x meets t
and 1 otherwise. Sum the cubes of these scores over all blocks.
This stays unchanged under every permitted relabelling. The 82 values
are distinct, so none of the listed classes can be equivalent. -/

namespace A18
namespace ClassCheck

def touch (a b : Nat) : Bool := (a &&& b) != 0

def joint (F : Code) (x t : Nat) : Nat :=
  F.countP fun y => touch x y && touch t y

def score (F : Code) (x : Nat) : Nat :=
  (common.map fun t => (if touch x t then 3 else 1) * joint F x t).sum

def fingerprint (F : Code) : Nat :=
  (F.map fun x => (score F x)^3).sum

/-- Arithmetic summaries are used only to *separate* these finite examples.
No converse claim for arbitrary equal summaries is needed. -/
theorem invariant {F G : Code} {s : Nat → Nat} (h : (F.map s).Perm G)
    (ht : (common.map s).Perm common)
    (hs : ∀ a ∈ common ++ F, ∀ b ∈ common ++ F,
      touch (s a) (s b) = touch a b) : fingerprint F = fingerprint G := by
  have hf : ∀ a ∈ F, a ∈ common ++ F :=
    fun a ha => List.mem_append.mpr (Or.inr ha)
  have hc : ∀ a ∈ common, a ∈ common ++ F :=
    fun a ha => List.mem_append.mpr (Or.inl ha)
  have hh : ∀ a ∈ F, ∀ t ∈ common, joint F a t = joint G (s a) (s t) := by
    intro a ha t htc
    unfold joint
    rw [← h.countP_eq, List.countP_map]
    refine List.countP_congr ?_
    intro b hb
    simp only [Function.comp_def, hs a (hf _ ha) b (hf _ hb), hs t (hc _ htc) b (hf _ hb)]
  have he : ∀ a ∈ F, score F a = score G (s a) := by
    intro a ha
    unfold score
    refine Eq.trans ?_ ((ht.map _).sum_nat)
    rw [List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left ?_
    intro t htc
    simp only [Function.comp_def, hs a (hf _ ha) t (hc _ htc), hh a ha t htc]
  unfold fingerprint
  refine Eq.trans ?_ ((h.map _).sum_nat)
  rw [List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left ?_
  intro a ha
  simp only [Function.comp_def, he a ha]

open GroupBound

private theorem touch_iff_nonempty {a b : Nat} (ha : a < 65536) :
    touch a b = false ↔ meet a b = 0 := by
  have h : (a &&& b) < 2 ^ 18 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  change ((a &&& b) != 0) = false ↔ lowCount 18 (a &&& b) = 0
  rw [lowCount_zero h]
  simp

/-- An arbitrary permutation of the 16 points preserves nonempty overlap. -/
theorem touch_pack {p : List Nat} (hp : p.Perm (List.range 16))
    {a b : Nat} (ha : a < 65536) : touch (pack a p) (pack b p) = touch a b := by
  have hl : p.length = 16 := hp.length_eq.trans List.length_range
  have he : meet (pack a p) (pack b p) = meet a b := by
    rw [projected hl, inside, hp.countP_eq, meet,
        show List.range 18 = List.range 16 ++ [16,17] by decide, List.countP_append]
    have h16 : a.testBit 16 = false := Nat.testBit_lt_two_pow ha
    have h17 : a.testBit 17 = false := Nat.testBit_lt_two_pow (by omega)
    simp [Nat.testBit_and, h16, h17]
  have hm := (touch_iff_nonempty (b := pack b p) (projected_lt hl a)).trans
    ((congrArg (· = 0) he).to_iff.trans (touch_iff_nonempty (b := b) ha).symm)
  cases h₁ : touch (pack a p) (pack b p) <;> cases h₂ : touch a b <;> simp_all

example : fingerprint [585, 674] = fingerprint [674, 585] := by decide +kernel
example : fingerprint [585] ≠ fingerprint [] := by decide +kernel

def values : List Nat := [
  25464942, 24099948, 23568945, 22284825, 22001209, 21997585, 21964681,
  21919249, 22576550, 23819220, 22512790, 21751605, 23755380, 22481344,
  21747393, 22431106, 21869697, 21830805, 21750480, 21791034, 21676046,
  21801399, 22466626, 21945957, 21858117, 22290857, 21626900, 22401051,
  23924323, 24659096, 23373642, 22669559, 22653683, 23983051, 21806361,
  23931007, 21863671, 24714822, 23867899, 21712869, 21766251, 22663529,
  22302936, 21541511, 34499520, 30330390, 27650284, 26929731, 26920101,
  26316168, 24942508, 24954190, 26217240, 24273717, 26772522, 26669240,
  24717051, 24118494, 24013322, 24013604, 24207261, 24006206, 24001952,
  22687674, 22676634, 23906820, 22460878, 22410492, 21922106, 23144680,
  22196153, 21452944, 21448900, 24209001, 23961006, 23713294, 23591412,
  23595234, 21777457, 22347670, 21663297, 21666441]

set_option maxHeartbeats 10000000 in
theorem computed : classes.map fingerprint = values := by decide +kernel

theorem unique_values : values.Nodup := by decide +kernel

theorem distinct : (classes.map fingerprint).Nodup := by
  rw [computed]
  exact unique_values

private theorem eq_of_map_nodup {xs : List Code} {a b : Code}
    (h : (xs.map fingerprint).Nodup) (ha : a ∈ xs) (hb : b ∈ xs)
    (he : fingerprint a = fingerprint b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | hai
    · rcases List.mem_cons.mp hb with rfl | hbi
      · rfl
      · exact False.elim (h.1 (List.mem_map.mpr ⟨b,hbi,he.symm⟩))
    · rcases List.mem_cons.mp hb with rfl | hbi
      · exact False.elim (h.1 (List.mem_map.mpr ⟨a,hai,he⟩))
      · exact ih h.2 hai hbi

theorem fingerprint_injective {F G : Code}
    (hF : F ∈ classes) (hG : G ∈ classes) (he : fingerprint F = fingerprint G) :
    F = G := eq_of_map_nodup distinct hF hG he

end ClassCheck

open ClassCheck
theorem classes_nodup : classes.Nodup :=
  (List.pairwise_map.mp distinct).imp fun e h => e (congrArg fingerprint h)

/-- The listed rows also represent pairwise distinct marked families.
This proves uniqueness of a representative, without assuming existence. -/
theorem classes_unique {F G : Code} (hF : F ∈ classes) (hG : G ∈ classes)
    {p : List Nat} (hp : p.Perm (List.range 16))
    (ht : (strip common p).Perm common) (hm : (strip F p).Perm G) : F = G := by
  apply fingerprint_injective hF hG
  apply invariant (s := fun w => pack w p) hm ht
  intro a ha b _
  apply touch_pack hp
  rcases List.mem_append.mp ha with ha | ha
  · have hb : common.all (fun w => decide (w < 65536)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hb a ha)
  · exact ((classes_valid _ hF).2.1 a ha).1

#print axioms classes_nodup
#print axioms classes_unique

end A18
