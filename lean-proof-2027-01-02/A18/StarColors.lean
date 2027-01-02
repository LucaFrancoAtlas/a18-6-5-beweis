import A18.StarTypes

namespace A18.StarTypes
open GroupBound

-- Colour 0 is unused. Colours 1 through 4 indicate the unique block.
def colour (a b c d i : Nat) : Nat :=
  if a.testBit i then 1 else if b.testBit i then 2 else
  if c.testBit i then 3 else if d.testBit i then 4 else 0

def bounded (L : List Nat) := ∀ n ∈ L, n ≤ 4

private theorem sum_counts {L : List Nat} (h : bounded L) :
    L.count 0 + L.count 1 + L.count 2 + L.count 3 + L.count 4 = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have H := ih fun n hn => h n (List.mem_cons_of_mem _ hn)
    have ha := h a List.mem_cons_self
    have e : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem colour_perm {L R : List Nat} (hl : L.length = R.length)
    (bl : bounded L) (br : bounded R)
    (h1 : L.count 1 = R.count 1) (h2 : L.count 2 = R.count 2)
    (h3 : L.count 3 = R.count 3) (h4 : L.count 4 = R.count 4) : L.Perm R := by
  apply List.perm_iff_count.mpr
  intro n
  by_cases hn : n ≤ 4
  · have e : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl
    · have hL := sum_counts bl
      have hR := sum_counts br
      omega
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · rw [List.count_eq_zero.mpr (fun hm => hn (bl n hm)),
        List.count_eq_zero.mpr (fun hm => hn (br n hm))]

private theorem lift_map {L R : List Nat} {f : Nat → Nat} (h : (L.map f).Perm R) :
    ∃ p : List Nat, p.Perm L ∧ p.map f = R := by
  induction R generalizing L with
  | nil =>
    have hl := h.length_eq
    simp at hl
    subst L
    exact ⟨[], .refl _, rfl⟩
  | cons a R ih =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (h.symm.subset List.mem_cons_self)
    have hp := List.perm_cons_erase hi
    have he := ((hp.symm.map f).trans h)
    rw [List.map_cons] at he
    obtain ⟨p,hp',he'⟩ := ih he.cons_inv
    exact ⟨i::p, (hp'.cons _).trans hp.symm, by rw [List.map_cons,he']⟩

example : ∃ p : List Nat, p.Perm [1,2,3] ∧ p.map (fun x => x%2) = [1,1,0] :=
  lift_map (by decide)

structure Rows (a b c d : Nat) : Prop where
  blocks : Packing [a,b,c,d]
  zero : ∀ w ∈ [a,b,c,d], w.testBit 0 = true

theorem rows_of {S : Code} (h : Packing S) (h0 : ∀ w ∈ S, w.testBit 0 = true)
    {a b c d : Nat} (hp : [a,b,c,d].Perm S) : Rows a b c d := by
  refine ⟨⟨fun w hw => h.1 w (hp.subset hw), ?_⟩, fun w hw => h0 w (hp.subset hw)⟩
  exact hp.symm.pairwise h.2 (by
    intro x y he
    unfold meet at *
    rw [Nat.and_comm y x]
    exact he)

variable {a b c d : Nat}
theorem Rows.criteria (r : Rows a b c d) {i : Nat} (hi : i ∈ List.range 16) (hne : 0 ≠ i) :
    a.testBit i = (colour a b c d i == 1) ∧ b.testBit i = (colour a b c d i == 2) ∧
    c.testBit i = (colour a b c d i == 3) ∧ d.testBit i = (colour a b c d i == 4) := by
  have he : link [a,b,c,d] 0 = [a,b,c,d] := List.filter_eq_self.mpr r.zero
  have h := Marked.pair_bound r.blocks.2 (by decide : 0 ∈ List.range 16) hi hne
  rw [co,he,degree,link,← List.countP_eq_length_filter] at h
  simp only [List.countP_cons, List.countP_nil] at h
  cases h1 : a.testBit i <;> cases h2 : b.testBit i <;>
    cases h3 : c.testBit i <;> cases h4 : d.testBit i <;>
    simp [colour,h1,h2,h3,h4] at h ⊢

theorem table_count {t w : Nat} (ht : t ∈ regs) (hw : Block w)
    {k : Nat} (he : ∀ i ∈ coords t, w.testBit i = (colour a b c d i == k)) :
    ((coords t).map (colour a b c d)).count k = if t ∈ misses w then 0 else 1 := by
  rw [List.count_eq_countP,List.countP_map]
  have hlt : meet w t ≤ 1 := by
    have hc : t ∈ common := by
      rw [show common = 7::regs by decide]
      exact List.mem_cons_of_mem _ ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    exact hw.2.2 _ hj
  have hn : (coords t).countP ((fun v => v == k) ∘ colour a b c d) =
      (coords t).countP w.testBit := List.countP_congr (fun i hi => by
        simp only [Function.comp_def,he i hi])
  rw [hn,meet_coords]
  simp [misses, ht]
  split <;> omega

def Matches (a b c d t : Nat) (cs : List Nat) : Prop :=
  (if t ∈ misses a then 0 else 1) = cs.count 1 ∧
  (if t ∈ misses b then 0 else 1) = cs.count 2 ∧
  (if t ∈ misses c then 0 else 1) = cs.count 3 ∧
  (if t ∈ misses d then 0 else 1) = cs.count 4

theorem Rows.column (r : Rows a b c d) {t : Nat} (ht : t ∈ regs) (cs : List Nat)
    (hl : cs.length = 3) (hb : bounded cs) (hc : Matches a b c d t cs) :
    ∃ p : List Nat, p.Perm (coords t) ∧ p.map (colour a b c d) = cs := by
  have hb' : bounded ((coords t).map (colour a b c d)) := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    unfold colour
    repeat' first | split | decide
  have hh : ∀ t ∈ regs, (coords t).length = 3 ∧
      ∀ i ∈ coords t, i ∈ List.range 16 ∧ 0 ≠ i := by decide +kernel
  obtain ⟨h3, hi⟩ := hh _ ht
  apply lift_map
  refine colour_perm (by rw [List.length_map,h3,hl]) hb' hb ?_ ?_ ?_ ?_
  · rw [table_count ht (r.blocks.1 a (by simp))
      (fun i hi' => (r.criteria (hi i hi').1 (hi i hi').2).1)]
    exact hc.1
  · rw [table_count ht (r.blocks.1 b (by simp))
      (fun i hi' => (r.criteria (hi i hi').1 (hi i hi').2).2.1)]
    exact hc.2.1
  · rw [table_count ht (r.blocks.1 c (by simp))
      (fun i hi' => (r.criteria (hi i hi').1 (hi i hi').2).2.2.1)]
    exact hc.2.2.1
  · rw [table_count ht (r.blocks.1 d (by simp))
      (fun i hi' => (r.criteria (hi i hi').1 (hi i hi').2).2.2.2)]
    exact hc.2.2.2
end A18.StarTypes
