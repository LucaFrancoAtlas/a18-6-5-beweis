import A18.Classes

namespace A18.Sat

/-- Union of all forbidden blocks containing point p. -/
def forbidden (p : Nat) : List Nat → Nat
  | [] => 0
  | f :: fs => if f.testBit p then f ||| forbidden p fs else forbidden p fs

/-- Remove p and its forbidden neighbours. -/
def afterPoint (B : List Nat) (p : Nat) (A : List Nat) : List Nat :=
  let bad := forbidden p B
  A.filter fun q => (q != p) && !(bad.testBit q)

/-- Check every possible first point by recursively requiring its neighbours
to contain no clique of size k. -/
def blocked (B : List Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | k + 1, A => A.all fun p => blocked B k (afterPoint B p A)

def triples := (List.range 5).map fun i => (7 : Nat) <<< (3*i)
def check (F : List Nat) := blocked (triples ++ F) 4 (List.range 16)

end A18.Sat
namespace A18
open GroupBound
namespace Sat

private theorem forbidden_witness {B : Code} {p q : Nat}
    (h : (forbidden p B).testBit q = true) :
    ∃ b ∈ B, b.testBit p = true ∧ b.testBit q = true := by
  induction B with
  | nil => simp [forbidden] at h
  | cons b B ih =>
    rw [forbidden] at h
    by_cases hp : b.testBit p = true
    · rw [if_pos hp, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨b, List.mem_cons_self, hp, h⟩
      · obtain ⟨c, hc, hp', hq⟩ := ih h
        exact ⟨c, List.mem_cons_of_mem _ hc, hp', hq⟩
    · rw [if_neg hp] at h
      obtain ⟨c, hc, hp', hq⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, hp', hq⟩

private theorem same_of_length_le_one {xs : List Nat} {p q : Nat}
    (hl : xs.length ≤ 1) (hp : p ∈ xs) (hq : q ∈ xs) : p = q := by
  match xs with
  | [] => simp at hp
  | [x] => simp only [List.mem_singleton] at hp hq; exact hp.trans hq.symm
  | _ :: _ :: _ => simp at hl

private theorem not_forbidden {B : Code} {w p q : Nat}
    (h : ∀ b ∈ B, meet w b ≤ 1)
    (hp : p ∈ List.range 18 ∧ w.testBit p = true)
    (hq : q ∈ List.range 18 ∧ w.testBit q = true)
    (hne : q ≠ p) : (forbidden p B).testBit q = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨b, hb, hbp, hbq⟩ := forbidden_witness hc
  have hl := h b hb
  rw [meet, List.countP_eq_length_filter] at hl
  apply hne
  refine same_of_length_le_one hl ?_ ?_
  · exact List.mem_filter.mpr ⟨hq.1, by simp [Nat.testBit_and, hq.2, hbq]⟩
  · exact List.mem_filter.mpr ⟨hp.1, by simp [Nat.testBit_and, hp.2, hbp]⟩

/-- Each chosen point excludes everything that shares a forbidden block
with it. Thus the remainder of an actual support is still in the search. -/
theorem blocked_sound {B : Code} {w : Nat} (h : ∀ b ∈ B, meet w b ≤ 1)
    {k : Nat} {A S : List Nat} (hb : blocked B k A = true)
    (hs : S ⊆ A) (hn : S.Nodup)
    (hw : ∀ p ∈ S, p ∈ List.range 18 ∧ w.testBit p = true) :
    S.length < k := by
  induction k generalizing A S with
  | zero => simp [blocked] at hb
  | succ k ih =>
    cases S with
    | nil => simp
    | cons p ps =>
      have hp := hw p List.mem_cons_self
      have hps : ∀ q ∈ ps, q ∈ List.range 18 ∧ w.testBit q = true :=
        fun q hq => hw q (List.mem_cons_of_mem _ hq)
      have hstep := List.all_eq_true.mp hb p (hs List.mem_cons_self)
      have hne := List.nodup_cons.mp hn
      have hsub : ps ⊆ afterPoint B p A := by
        intro q hq
        have hqp : q ≠ p := fun e => hne.1 (e ▸ hq)
        refine List.mem_filter.mpr ⟨hs (List.mem_cons_of_mem _ hq), ?_⟩
        simp [hqp, not_forbidden h hp (hps q hq) hqp]
      exact Nat.succ_lt_succ (ih hstep hsub hne.2 hps)

theorem check_sound {F : Code} (h : check F = true) (w : Nat)
    (hw : w < 65536) (hw4 : meet w w = 4)
    (ht : ∀ i ∈ List.range 5, meet w (7 <<< (3*i)) ≤ 1)
    (hf : ∀ f ∈ F, meet w f ≤ 1) : False := by
  have hall : ∀ b ∈ triples ++ F, meet w b ≤ 1 := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      exact ht i hi
    · exact hf b hb
  have h16 : w.testBit 16 = false := Nat.testBit_lt_two_pow hw
  have h17 : w.testBit 17 = false := Nat.testBit_lt_two_pow (by omega)
  rw [meet, Nat.and_self, show List.range 18 = List.range 16 ++ [16,17] by decide,
      List.countP_append] at hw4
  simp [h16, h17, List.countP_eq_length_filter] at hw4
  let S := (List.range 16).filter w.testBit
  have hn : S.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have hs : S ⊆ List.range 16 := List.filter_sublist.subset
  have hp : ∀ p ∈ S, p ∈ List.range 18 ∧ w.testBit p = true := by
    intro p hmem
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hmem
    exact ⟨List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp h1) (by decide)), h2⟩
  have hlt : S.length < 4 := blocked_sound hall (k := 4) h hs hn hp
  exact Nat.lt_irrefl _ (hw4 ▸ hlt : 4 < 4)

end Sat
end A18
namespace A18
open GroupBound

-- Tiny positive and negative controls. With [3], points 0 and 1 already
-- lie together in a block. Removing it allows the pair again.
example : Sat.blocked [3] 2 [0,1] = true := by decide +kernel
example : Sat.blocked [] 2 [0,1] = false := by decide +kernel

-- Removing the first block of the first row makes an extension possible.
example : Sat.check ((classes.headD []).drop 1) = false := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem saturation_checks : classes.all Sat.check = true := by decide +kernel

/-- No one of the 82 listed families permits an additional 4-block.
This local assertion makes no assumption about classification. -/
theorem saturated {F : Code} (h : F ∈ classes) (w : Nat) (hw : w < 65536)
    (hw4 : meet w w = 4) (ht : ∀ i ∈ List.range 5, meet w (7 <<< (3*i)) ≤ 1)
    (hf : ∀ f ∈ F, meet w f ≤ 1) : False :=
  Sat.check_sound (List.all_eq_true.mp saturation_checks F h) w hw hw4 ht hf

#print axioms saturated

end A18
