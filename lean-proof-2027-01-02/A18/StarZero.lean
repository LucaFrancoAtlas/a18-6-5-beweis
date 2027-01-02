import A18.Marked

namespace A18
open Incidence GroupBound
namespace Marked

theorem zeros_count {f : Nat → Nat} {P : List Nat} (h : ∀ x ∈ P, f x ≤ 1) :
    total f P + P.countP (fun x => f x == 0) = P.length := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    rw [total,List.countP_cons,List.length_cons]
    simp only [beq_iff_eq]
    split <;> omega

theorem one_hole {f : Nat → Nat} {P : List Nat} (h : ∀ x ∈ P, f x ≤ 1)
    (hs : total f P + 1 = P.length) :
    ∃ u ∈ P, ∀ y ∈ P, f y = if y = u then 0 else 1 := by
  have hc : P.countP (fun x => f x == 0) = 1 := by
    have hh := zeros_count h
    omega
  rw [List.countP_eq_length_filter] at hc
  have he : ∃ u, P.filter (fun x => f x == 0) = [u] := by
    generalize (P.filter _) = K at hc ⊢
    match K with
    | [] => simp at hc
    | [u] => exact ⟨u,rfl⟩
    | _ :: _ :: _ => simp at hc
  obtain ⟨u,hu⟩ := he
  have hu' := List.mem_filter.mp (hu.symm ▸ (List.mem_cons_self : u ∈ [u]) :
    u ∈ P.filter (fun x => f x == 0))
  refine ⟨u,hu'.1,?_⟩
  intro y hy
  split
  · next heq => exact heq.symm ▸ beq_iff_eq.mp hu'.2
  · next hne =>
      have hy0 : f y ≠ 0 := by
        intro heq
        have hm : y ∈ P.filter (fun x => f x == 0) :=
          List.mem_filter.mpr ⟨hy,beq_iff_eq.mpr heq⟩
        rw [hu] at hm
        exact hne (List.mem_singleton.mp hm)
      have hb := h y hy
      omega

example : ∃ u ∈ [3,4], ∀ y ∈ [3,4], (if y = 4 then 1 else 0) = if y = u then 0 else 1 :=
  one_hole (f := fun y => if y = 4 then 1 else 0) (by decide) (by decide)

theorem mem_tail {y : Nat} :
    y ∈ List.range' 3 13 ↔ y ∈ List.range 16 ∧ 3 ≤ y := by
  rw [List.mem_range',List.mem_range]
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · rintro ⟨hy,h3⟩
    exact ⟨y-3,by omega,by omega⟩

end Marked

/-- After fixing 0, the other three coordinates of every block
are outside its triple. Of the thirteen available positions, twelve
are used once and exactly one is unused. -/
theorem star_zero {S : Code} (h : Packing S) (hl : S.length = 4)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) :
    ∃ u, u ∈ List.range 16 ∧ 3 ≤ u ∧ ∀ y ∈ List.range 16, 3 ≤ y →
      degree S y = if y = u then 0 else 1 := by
  have he : link S 0 = S := List.filter_eq_self.mpr h0
  have hc (y : Nat) : co S 0 y = degree S y := by rw [co,he]
  have h7 : ∀ w ∈ S, meet w 7 ≤ 1 := fun w hw => (h.1 w hw).2.2 0 (by decide)
  have ha : degree S 1 = 0 := by
    rw [← hc]
    exact Marked.pair_zero (by decide) (by decide) (by decide) h7 (by decide) (by decide)
  have hb : degree S 2 = 0 := by
    rw [← hc]
    exact Marked.pair_zero (by decide) (by decide) (by decide) h7 (by decide) (by decide)
  have hh : degree S 0 = 4 := by rw [degree, he, hl]
  have hsum := Marked.sum4 h.1
  rw [hl,show List.range 16 = 0 :: 1 :: 2 :: List.range' 3 13 by decide,
      total,total,total,ha,hb,hh] at hsum
  have hu : ∀ y ∈ List.range' 3 13, degree S y ≤ 1 := by
    intro y hy
    obtain ⟨hy,h3⟩ := Marked.mem_tail.mp hy
    rw [← hc]
    exact Marked.pair_bound h.2 (by decide) hy (by omega)
  obtain ⟨u, hmem, hu⟩ := Marked.one_hole hu (by rw [List.length_range']; omega)
  obtain ⟨h16,h3⟩ := Marked.mem_tail.mp hmem
  exact ⟨u, h16, h3, fun y hy h3 => hu y (Marked.mem_tail.mpr ⟨hy,h3⟩)⟩

/-- The order of the four distinguished blocks is immaterial.
All intersections within and across the two parts satisfy the packing bound. -/
theorem split_star {F : Code} (h : Family F) (h4 : degree F 0 = 4) :
    ∃ S T : Code, (S ++ T).Perm F ∧ S.length = 4 ∧ T.length = 11 ∧
      Packing S ∧ Packing T ∧ (∀ s ∈ S, s.testBit 0 = true) ∧
      (∀ t ∈ T, t.testBit 0 = false) ∧ (∀ s ∈ S, ∀ t ∈ T, meet s t ≤ 1) := by
  have hp : (link F 0 ++ rest F 0).Perm F := List.filter_append_perm _ _
  have hs : Packing (link F 0) :=
    ⟨fun _ hw => h.2.1 _ (List.mem_filter.mp hw).1,h.2.2.filter _⟩
  have ht : Packing (rest F 0) :=
    ⟨fun _ hw => h.2.1 _ (List.mem_filter.mp hw).1,h.2.2.filter _⟩
  have hl := rest_length F 0
  rw [h4,h.1] at hl
  have hcross := hp.symm.pairwise h.2.2 (by
    intro a b hab
    unfold meet at hab ⊢
    rw [Nat.and_comm b a]
    exact hab)
  refine ⟨_,_,hp,h4,by omega,hs,ht,?_,?_,(List.pairwise_append.mp hcross).2.2⟩
  · exact fun _ hw => (List.mem_filter.mp hw).2
  · intro w hw
    simpa using (List.mem_filter.mp hw).2

#print axioms star_zero
#print axioms split_star
end A18
