import A18.Pool
import A18.FastCheck

namespace A18
open GroupBound

-- Three positions, two ones and one forbidden pair.
example : ((masks 3 2).filter (fun w => fastOne w 3)) = [5,6] := by decide +kernel
example : (([5,6] : Code).filter (fun w => w.testBit 0)) = [5] := by decide +kernel
example : (([5,6] : Code).filter (fun w =>
    !w.testBit 0 && [5].all (fastOne w))) = [6] := by decide +kernel
example : fitsFast [7,11] [7] = [11] := by decide +kernel

theorem mem_four {w : Nat} : w ∈ masks 16 4 ↔ w < 65536 ∧ meet w w = 4 := by
  have he (h : w < 65536) : meet w w = lowCount 16 w := by
    unfold meet
    rw [Nat.and_self]
    change lowCount 18 w = lowCount 16 w
    rw [lowCount_step_lt (n := 17) (x := w) (by omega), lowCount_step_lt (n := 16) h]
  rw [mem_masks]
  exact ⟨fun ⟨h, hc⟩ => ⟨h, by rwa [he h]⟩,
         fun ⟨h, hc⟩ => ⟨h, by rwa [← he h]⟩⟩

/-- All four-point masks meeting each of the five fixed triples at most once. -/
def blocks : Code := (masks 16 4).filter fun w => common.all (fastOne w)

/-- Possible blocks of the second link, before imposing pairwise conditions. -/
def allowed (F : Code) : Code := fitsFast blocks F

/-- Possible individual blocks through the marked point. -/
def stars : Code := blocks.filter fun w => w.testBit 0

/-- Possible blocks off the marked point after fixing a star A. -/
def prolong (A : Code) : Code :=
  blocks.filter fun w => !w.testBit 0 && A.all (fastOne w)

theorem mem_blocks {w : Nat} : w ∈ blocks ↔ Block w := by
  simp only [blocks,List.mem_filter,mem_four,common,List.all_map,
    Function.comp_def,List.all_eq_true,fastOne_eq,decide_eq_true_eq,Block,and_assoc]

theorem mem_allowed {F : Code} {w : Nat} :
    w ∈ allowed F ↔ Block w ∧ ∀ f ∈ F, ok w f = true := by
  simp only [allowed,fitsFast,List.mem_filter,mem_blocks,List.all_eq_true,fastOK_eq]

theorem mem_stars {w : Nat} : w ∈ stars ↔ Block w ∧ w.testBit 0 = true := by
  simp only [stars,List.mem_filter,mem_blocks]

theorem mem_prolong {A : Code} {w : Nat} :
    w ∈ prolong A ↔ Block w ∧ w.testBit 0 = false ∧ ∀ a ∈ A, meet w a ≤ 1 := by
  simp only [prolong,List.mem_filter,mem_blocks,Bool.and_eq_true,Bool.not_eq_true',
    List.all_eq_true,fastOne_eq,decide_eq_true_eq]

theorem partners_subset {F G : Code} (h : Partners F G) : G ⊆ allowed F :=
  fun w hw => mem_allowed.mpr ⟨h.1.2.1 w hw, h.2 w hw⟩

theorem link_subset {F : Code} (h : Family F) : link F 0 ⊆ stars := by
  intro w hw
  obtain ⟨hw,h0⟩ := List.mem_filter.mp hw
  exact mem_stars.mpr ⟨h.2.1 w hw, h0⟩

theorem rest_subset {F : Code} (h : Family F) : rest F 0 ⊆ prolong (link F 0) := by
  have hp : (link F 0 ++ rest F 0).Perm F := List.filter_append_perm _ _
  have hx := hp.symm.pairwise h.2.2 (by
    intro a b hab
    unfold meet at hab ⊢
    rw [Nat.and_comm b a]
    exact hab)
  intro w hw
  have hm := List.mem_filter.mp hw
  refine mem_prolong.mpr ⟨h.2.1 w hm.1, by simpa using hm.2, ?_⟩
  intro a ha
  have hu := (List.pairwise_append.mp hx).2.2 a ha w hw
  unfold meet at hu ⊢
  rwa [Nat.and_comm w a]

theorem blocks_sorted : blocks.Pairwise (· < ·) := (masks_sorted _ _).filter _
theorem stars_sorted : stars.Pairwise (· < ·) := blocks_sorted.filter _
theorem allowed_sorted (F : Code) : (allowed F).Pairwise (· < ·) := by
  unfold allowed fitsFast
  exact blocks_sorted.filter _
theorem prolong_sorted (A : Code) : (prolong A).Pairwise (· < ·) := blocks_sorted.filter _

set_option maxHeartbeats 3000000 in
theorem blocks_length : blocks.length = 675 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem stars_length : stars.length = 162 := by decide +kernel

#print axioms partners_subset
#print axioms link_subset
#print axioms rest_subset
#print axioms blocks_length
#print axioms stars_length
end A18
