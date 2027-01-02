import A18.Stars
import A18.Model
import A18.Incidence

namespace A18
open GroupBound Incidence

namespace Marked

-- A pair of shared coordinates is impossible for a pair of blocks.
theorem distinct {a b x y : Nat} (h : meet a b ≤ 1) (hx : x ∈ List.range 16)
    (hy : y ∈ List.range 16) (hxy : x ≠ y)
    (ax : a.testBit x = true) (ay : a.testBit y = true)
    (bx : b.testBit x = true) (by' : b.testBit y = true) : False := by
  have hxp : x ∈ points := List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hx) (by decide))
  have hyp : y ∈ points := List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hy) (by decide))
  obtain ⟨q, _, hq⟩ := coord_perm hxp hyp hxy
  rw [cut hq] at h
  simp [ax,ay,bx,by'] at h

theorem pair_bound {F : Code} (h : F.Pairwise (fun a b => meet a b ≤ 1))
    {x y : Nat} (hx : x ∈ List.range 16) (hy : y ∈ List.range 16)
    (hxy : x ≠ y) : co F x y ≤ 1 := by
  let L := link (link F x) y
  have hm : ∀ w ∈ L, w.testBit x = true ∧ w.testBit y = true :=
    fun w hw => ⟨(both.mp hw).1.2, (both.mp hw).2⟩
  have hp : L.Pairwise (fun a b => meet a b ≤ 1) := (h.filter _).filter _
  have hn : L.Pairwise (fun _ _ => False) := by
    apply hp.imp_of_mem
    intro a b ha hb he
    exact distinct he hx hy hxy (hm a ha).1 (hm a ha).2 (hm b hb).1 (hm b hb).2
  change L.length ≤ 1
  clear hp hm
  generalize L = T at *
  match T with
  | [] => decide
  | [_] => simp
  | a :: b :: T => exact (List.pairwise_cons.mp hn).1 b List.mem_cons_self |>.elim

-- Smallest nontrivial pair of blocks with one shared coordinate.
example : co [3,5] 0 1 ≤ 1 := pair_bound (by decide) (by decide) (by decide) (by decide)
example : Packing [585,1169] := by
  unfold Packing Block
  decide
example : (List.range 16).countP (fun i => !(7 : Nat).testBit i) = 13 := by decide

theorem sum4 {F : Code} (h : ∀ w ∈ F, Block w) :
    total (degree F) (List.range 16) = F.length * 4 := by
  induction F with
  | nil => rfl
  | cons w F ih =>
    obtain ⟨hw,h4,_⟩ := h w List.mem_cons_self
    have h16 : w.testBit 16 = false := Nat.testBit_lt_two_pow hw
    have h17 : w.testBit 17 = false := Nat.testBit_lt_two_pow (by omega)
    rw [meet, Nat.and_self, show List.range 18 = List.range 16 ++ [16,17] by decide,
        List.countP_append] at h4
    simp [h16,h17] at h4
    rw [totalCons, ih (fun v hv => h v (by simp [hv])), List.length_cons, Nat.succ_mul, h4]

/-- Every marked coordinate is in the indicated triple.
Exactly thirteen of the sixteen coordinates lie outside that triple. -/
theorem marker_data : ∀ x ∈ List.range 15,
    x / 3 ∈ List.range 5 ∧ ((7 : Nat) <<< (3*(x/3))).testBit x = true ∧
    (List.range 16).countP (fun y => !((7 : Nat) <<< (3*(x/3))).testBit y) = 13 := by
  decide +kernel

theorem pair_zero {F : Code}
    {x y t : Nat} (hx : x ∈ List.range 16) (hy : y ∈ List.range 16)
    (hxy : x ≠ y) (ht : ∀ w ∈ F, meet w t ≤ 1)
    (tx : t.testBit x = true) (ty : t.testBit y = true) :
    co F x y = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨⟨hw,ax⟩,ay⟩ := both.mp hw
  exact distinct (ht w hw) hx hy hxy ax ay tx ty

theorem inc_link {F : Code} (h : Packing F) (x : Nat) :
    total (degree (link F x)) (List.range 16) = degree F x * 4 :=
  sum4 (F := link F x) fun _ hw => h.1 _ (List.mem_filter.mp hw).1

end Marked

/-- Only the isolated sixteenth coordinate can have degree five. -/
theorem packing_le5 {F : Code} (h : Packing F)
    {x : Nat} (hx : x ∈ List.range 16) : degree F x ≤ 5 := by
  have H := capacity (degree (link F x)) (List.range 16) (fun _ => false) x 1
    List.nodup_range (by
      intro y hy hxy
      exact Marked.pair_bound h.2 hx hy hxy)
  rw [Marked.inc_link h, if_pos hx, List.length_range,
      show (List.range 16).countP (fun _ => false) = 0 by decide] at H
  change degree F x * 4 ≤ _ + (co F x x - 1) at H
  rw [co_self] at H
  omega

/-- Each block through x uses three distinct points outside x's triple.
Those triples are disjoint, and thirteen points are available. -/
theorem packing_le4 {F : Code} (h : Packing F)
    {x : Nat} (hx : x ∈ List.range 15) : degree F x ≤ 4 := by
  have hx16 : x ∈ List.range 16 :=
    List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hx) (by decide))
  obtain ⟨ht,tx,ht13⟩ := Marked.marker_data x hx
  let t := (7 : Nat) <<< (3*(x/3))
  have H := capacity (degree (link F x)) (List.range 16) (fun y => !t.testBit y) x 0
    List.nodup_range (by
      intro y hy hxy
      change co F x y ≤ _
      cases ty : t.testBit y with
      | false => simpa [ty] using Marked.pair_bound h.2 hx16 hy hxy
      | true =>
        have hb : ∀ w ∈ F, meet w t ≤ 1 := fun w hw => (h.1 w hw).2.2 _ ht
        rw [Marked.pair_zero hx16 hy hxy hb tx ty]
        exact Nat.zero_le _)
  change (List.range 16).countP (fun y => !t.testBit y) = 13 at ht13
  rw [Marked.inc_link h, if_pos hx16, List.length_range, ht13] at H
  change degree F x * 4 ≤ _ + (co F x x - 0) at H
  rw [co_self] at H
  omega

theorem marked_bound {F : Code} (h : Packing F) :
    F.length * 4 ≤ 50 + (List.range 15).countP (fun y => degree F y == 4) := by
  have H := capacity (degree F) (List.range 16) (fun y => decide (y < 15) && degree F y == 4)
    15 3 List.nodup_range (by
      intro y hy hxy
      have hy16 := List.mem_range.mp hy
      have hy15 : y < 15 := by omega
      have hb := packing_le4 h (List.mem_range.mpr hy15)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      split <;> omega)
  have he : (List.range 16).countP (fun y => decide (y < 15) && degree F y == 4) =
      (List.range 15).countP (fun y => degree F y == 4) := by
    rw [show List.range 16 = List.range 15 ++ [15] by decide, List.countP_append,
      show [15].countP (fun y => decide (y < 15) && degree F y == 4) = 0 by rfl, Nat.add_zero]
    apply Nat.le_antisymm
    · apply List.countP_mono_left
      intro y _ hg
      simp only [Bool.and_eq_true] at hg
      exact hg.2
    · apply List.countP_mono_left
      intro y hy hg
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨List.mem_range.mp hy,hg⟩
  have h15 : 15 ∈ List.range 16 := by decide
  have hmax := packing_le5 h h15
  rw [Marked.sum4 h.1, if_pos h15, List.length_range, he] at H
  omega

/-- At least ten possible choices for the distinguished point. -/
theorem ten_marked {F : Code} (h : Family F) :
    10 ≤ (List.range 15).countP (fun y => degree F y == 4) := by
  have H := marked_bound h.2
  rw [h.1] at H
  omega

theorem exists_marked {F : Code} (h : Family F) :
    ∃ p ∈ List.range 15, degree F p = 4 := by
  have hp := List.countP_pos_iff.mp
    (Nat.lt_of_lt_of_le (by decide : 0 < 10) (ten_marked h))
  simpa only [beq_iff_eq] using hp

#print axioms packing_le5
#print axioms packing_le4
#print axioms ten_marked
#print axioms exists_marked
end A18
