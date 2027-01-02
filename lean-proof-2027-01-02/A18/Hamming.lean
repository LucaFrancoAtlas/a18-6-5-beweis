import A18.Basic

/-! Mask semantics. Only the 18 coordinates of a word are counted. -/
namespace A18
open GroupBound

def weight (w : Nat) : Nat := points.countP (w.testBit ·)

def hamming (a b : Nat) : Nat :=
  points.countP (fun i => a.testBit i != b.testBit i)

def HammingCode (C : Code) : Prop :=
  C.Nodup ∧ (∀ w ∈ C, w < 262144 ∧ weight w = 5) ∧
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 6 ≤ hamming a b

theorem meet_self (w : Nat) : meet w w = weight w := by
  simp [meet, weight, points]

theorem distance_weight (a b : Nat) :
    hamming a b + 2 * meet a b = weight a + weight b := by
  unfold hamming weight meet
  change points.countP (fun i => a.testBit i != b.testBit i) +
    2 * points.countP (fun i => (a &&& b).testBit i) =
    points.countP (a.testBit ·) + points.countP (b.testBit ·)
  generalize points = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.countP_cons, Nat.testBit_and] at ih ⊢
    cases a.testBit i <;> cases b.testBit i <;> simp <;> omega

theorem hamming_comm (a b : Nat) : hamming a b = hamming b a := by
  have h := distance_weight a b
  have g := distance_weight b a
  unfold meet at h g
  rw [Nat.and_comm b a] at g
  omega

theorem ok_iff_dist {a b : Nat} (ha : weight a = 5) (hb : weight b = 5) :
    ok a b = true ↔ 6 ≤ hamming a b := by
  simp only [ok, decide_eq_true_eq]
  have h := distance_weight a b
  omega

private theorem all_pairs {R : Nat → Nat → Prop} (hsym : ∀ a b, R a b → R b a)
    {C : Code} (hp : C.Pairwise R) : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → R a b := by
  induction C with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hp
    intro a ha b hb hn
    rcases List.mem_cons.mp ha with rfl | ha₁ <;>
      rcases List.mem_cons.mp hb with rfl | hb₁
    · exact False.elim (hn rfl)
    · exact hx _ hb₁
    · exact hsym _ _ (hx _ ha₁)
    · exact ih ht _ ha₁ _ hb₁ hn

private theorem pairwise_dist {C : Code} :
    C.Pairwise (fun a b => 6 ≤ hamming a b) ↔
      C.Nodup ∧ (∀ a ∈ C, ∀ b ∈ C, a ≠ b → 6 ≤ hamming a b) := by
  constructor
  · intro hp
    constructor
    · apply hp.imp
      intro a b hab heq
      subst b
      have h := distance_weight a a
      rw [meet_self] at h
      omega
    · exact all_pairs (fun a b h => by rwa [hamming_comm]) hp
  · rintro ⟨hn, he⟩
    exact hn.imp_of_mem (fun {a b} ha hb h => he a ha b hb h)

theorem valid_iff_hamming {C : Code} : Valid C ↔ HammingCode C := by
  unfold Valid HammingCode
  simp only [meet_self]
  constructor
  · rintro ⟨hw, hp⟩
    have hu : C.Pairwise (fun a b => 6 ≤ hamming a b) :=
      hp.imp_of_mem fun {a b} ha hb h => (ok_iff_dist (hw a ha).2 (hw b hb).2).mp h
    obtain ⟨hn, he⟩ := pairwise_dist.mp hu
    exact ⟨hn, hw, he⟩
  · rintro ⟨hn, hw, he⟩
    refine ⟨hw, ?_⟩
    exact (pairwise_dist.mpr ⟨hn, he⟩).imp_of_mem
      (fun {a b} ha hb h => (ok_iff_dist (hw a ha).2 (hw b hb).2).mpr h)

#print axioms valid_iff_hamming
end A18
