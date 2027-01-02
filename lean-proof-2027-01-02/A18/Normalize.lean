import A18.Stars

namespace A18
namespace Relabel

-- one triple, then two disjoint triples in reverse order
example : pack 7 [1,2,0,3] = 7 := by decide
example : pack 7 [4,5,3,1,2,0,6] = 7 <<< 3 ∧ pack 56 [4,5,3,1,2,0,6] = 7 := by decide

theorem zeros_before {w : Nat} {s : List Nat} (h : ∀ i ∈ s, w.testBit i = false)
    (t : List Nat) : pack w (s ++ t) = pack w t <<< s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.cons_append, pack, h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), List.length_cons, Nat.shiftLeft_succ]
    simp

theorem zeros {w : Nat} {s : List Nat} (h : ∀ i ∈ s, w.testBit i = false) :
    pack w s = 0 := by
  simpa [pack, Nat.shiftLeft_eq] using zeros_before h []

theorem ones_before {w : Nat} {s t : List Nat} (h : ∀ i ∈ s, w.testBit i = true)
    (hz : pack w t = 0) : pack w (s ++ t) + 1 = 2 ^ s.length := by
  induction s with
  | nil => simp [hz]
  | cons i s ih =>
    rw [List.cons_append, pack, h i List.mem_cons_self, if_pos rfl,
      List.length_cons, Nat.pow_succ, ← ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    omega

/-- If the three occupied coordinates appear together, their position
alone determines the packed mask. Any internal order is permitted. -/
theorem pack_middle {w : Nat} {p a t b : List Nat}
    (hn : p.Nodup) (hp : (a ++ (t ++ b)).Perm p)
    (ht : t.Perm (tail3 p w)) (hl : (tail3 p w).length = 3) :
    pack w (a ++ (t ++ b)) = 7 <<< a.length := by
  obtain ⟨_, htb, ha⟩ := List.nodup_append.mp (hp.nodup_iff.mpr hn)
  have hb := (List.nodup_append.mp htb).2.2
  have ha0 : ∀ i ∈ a, w.testBit i = false := by
    intro i hi
    have him := hp.subset (List.mem_append.mpr (Or.inl hi))
    cases hbit : w.testBit i with
    | false => rfl
    | true =>
      have hit : i ∈ t := ht.mem_iff.mpr (List.mem_filter.mpr ⟨him,hbit⟩)
      exact False.elim (ha i hi i (List.mem_append.mpr (Or.inl hit)) rfl)
  have hb0 : ∀ i ∈ b, w.testBit i = false := by
    intro i hi
    have him := hp.subset (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hi))))
    cases hbit : w.testBit i with
    | false => rfl
    | true =>
      have hit : i ∈ t := ht.mem_iff.mpr (List.mem_filter.mpr ⟨him,hbit⟩)
      exact False.elim (hb i hit i hi rfl)
  have ht1 : ∀ i ∈ t, w.testBit i = true :=
    fun i hi => (List.mem_filter.mp (ht.mem_iff.mp hi)).2
  have h7 := ones_before ht1 (zeros hb0)
  rw [ht.length_eq, hl] at h7
  rw [zeros_before ha0, show pack w (t ++ b) = 7 by omega]

example : pack 7 ([4,5,3] ++ ([1,2,0] ++ [6])) = 7 <<< 3 := by
  apply pack_middle (p := [4,5,3,1,2,0,6])
  · decide
  · exact .refl _
  · exact .refl _
  · decide

theorem flat_perm {K : List Nat} {f g : Nat → List Nat}
    (h : ∀ w ∈ K, (f w).Perm (g w)) :
    (K.flatMap f).Perm (K.flatMap g) := by
  induction K with
  | nil => exact .refl _
  | cons w K ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h w List.mem_cons_self).append (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem flat_len {K : List Nat} {f : Nat → List Nat}
    (h : ∀ w ∈ K, (f w).length = 3) : (K.flatMap f).length = 3 * K.length := by
  induction K with
  | nil => rfl
  | cons w K ih =>
    rw [List.flatMap_cons, List.length_append, h w List.mem_cons_self,
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv)), List.length_cons, Nat.mul_succ]
    omega

/-- This works for any number of consecutive disjoint triples. -/
theorem pack_order {K p r : List Nat} {f : Nat → List Nat}
    (hn : p.Nodup) (hp : (K.flatMap f ++ r).Perm p)
    (ht : ∀ w ∈ K, (f w).Perm (tail3 p w))
    (hl : ∀ w ∈ K, (tail3 p w).length = 3)
    {i : Nat} (hi : i < K.length) :
    pack K[i] (K.flatMap f ++ r) = 7 <<< (3*i) := by
  let a := (K.take i).flatMap f
  let b := (K.drop (i+1)).flatMap f ++ r
  have he : K.flatMap f ++ r = a ++ (f K[i] ++ b) := by
    have H := List.take_append_drop i K
    rw [List.drop_eq_getElem_cons hi] at H
    exact (by
      have hh := congrArg (fun s : List Nat => s.flatMap f ++ r) H
      simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc] at hh
      exact hh.symm)
  have hla : a.length = 3*i := by
    have hw : ∀ w ∈ K.take i, (f w).length = 3 := by
      intro w hw
      have hm := List.mem_of_mem_take hw
      exact (ht w hm).length_eq.trans (hl w hm)
    exact (flat_len hw).trans (congrArg (3 * ·) (List.length_take_of_le (Nat.le_of_lt hi)))
  have hw := List.getElem_mem hi
  rw [he] at hp ⊢
  rw [pack_middle hn hp (ht _ hw) (hl _ hw), hla]

-- Test the general lemma on two consecutive triples in reverse order.
example : pack 7 ([56,7].flatMap (tail3 [4,5,3,1,2,0,6]) ++ [6]) = 7 <<< 3 := by
  have h := pack_order (K := [56,7]) (f := tail3 [4,5,3,1,2,0,6])
    (p := [4,5,3,1,2,0,6]) (r := [6]) (by decide)
    (.refl _) (fun _ _ => .refl _) (by decide) (i := 1) (by decide)
  exact h
end Relabel

/-- The order K of the common words and the order f of the three
remaining coordinates within each word can both be specified.
The last of the sixteen coordinates is the unoccupied one. -/
theorem normalize_order {C : Code} (h : Valid C) {x y : Nat} {q : List Nat}
    (hq : (x::y::q).Perm points) (hc : co C x y = 5)
    {K : List Nat} (hK : K.Perm (link (link C x) y)) {f : Nat → List Nat}
    (hf : ∀ w ∈ K, (f w).Perm (tail3 q w)) :
    ∃ r : List Nat, r.length = 1 ∧ (K.flatMap f ++ r).Perm q ∧
      ∀ i (hi : i < K.length), pack K[i] (K.flatMap f ++ r) = 7 <<< (3*i) := by
  obtain ⟨hl,hn,hs,hu⟩ := triples h hq
  have hp := (Relabel.flat_perm hf).trans (hK.flatMap_right (tail3 q))
  have hs' : K.flatMap f ⊆ q := fun _ hmem => hu (hp.subset hmem)
  obtain ⟨r, hr⟩ := extend_perm (hp.nodup_iff.mpr hn) hs'
  have hqn : q.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp
      (hq.nodup_iff.mpr List.nodup_range)).2).2
  refine ⟨r, ?_, hr, ?_⟩
  · have hh := hr.length_eq
    rw [List.length_append, hp.length_eq, hs] at hh
    have hhq := hq.length_eq
    rw [List.length_cons, List.length_cons, show points.length = 18 by rfl] at hhq
    change (link (link C x) y).length = 5 at hc
    omega
  · intro i hi
    exact Relabel.pack_order hqn hr hf (fun w hw => hl w (hK.subset hw)) hi

/-- Two distinct centres sharing five words determine a relabelling
of the other sixteen coordinates with the exact five standard masks. -/
theorem normalize {C : Code} (h : Valid C) {x y : Nat}
    (hx : x ∈ points) (hy : y ∈ points) (hxy : x ≠ y) (hc : co C x y = 5) :
    ∃ p : List Nat, p.length = 16 ∧ (x::y::p).Perm points ∧
      ∀ i ∈ List.range 5, ∃ w ∈ link (link C x) y, pack w p = 7 <<< (3*i) := by
  obtain ⟨q, hq16, hq⟩ := coord_perm hx hy hxy
  let K := link (link C x) y
  obtain ⟨r, _, hr, he⟩ := normalize_order h hq hc (List.Perm.refl K)
    (f := tail3 q) (fun _ _ => .refl _)
  refine ⟨_, hr.length_eq.trans hq16, ((hr.cons y).cons x).trans hq, ?_⟩
  intro i hi
  have hiK : i < K.length := by
    change K.length = 5 at hc
    rw [hc]
    exact List.mem_range.mp hi
  exact ⟨K[i], List.getElem_mem hiK, he i hiK⟩

#print axioms normalize_order
#print axioms normalize
end A18
