import A18.MoveZero
import A18.StarZero

/-! Star types at the marked point 0.
The four non-initial triples form the columns. For each of the four blocks
through 0, record which columns are missed. We work up to row and column
permutations. -/
namespace A18.StarTypes
open GroupBound Incidence

def regs : List Nat := [56,448,3584,28672]
def coords (t : Nat) := (List.range 18).filter t.testBit
def misses (w : Nat) := regs.filter fun t => meet w t == 0

example : misses 585 = [28672] := by decide +kernel
example : misses (1 + 8 + 64 + 32768) = [3584,28672] := by decide +kernel

theorem meet_coords (w t : Nat) : (coords t).countP w.testBit = meet w t := by
  simp [coords, List.countP_filter, meet, Nat.testBit_and]

private theorem meet_regs {w : Nat} (h : Block w) : ∀ t ∈ regs, meet w t ≤ 1 := by
  intro t ht
  have hc : t ∈ common := by
    rw [show common = 7::regs by decide]
    exact List.mem_cons_of_mem _ ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  exact h.2.2 i hi


theorem row_length {w : Nat} (hw : Block w) (h0 : w.testBit 0 = true) :
    (misses w).length = 1 + (if w.testBit 15 then 1 else 0) := by
  obtain ⟨hlt,h4,ht⟩ := hw
  have h16 : w.testBit 16 = false := Nat.testBit_lt_two_pow hlt
  have h17 : w.testBit 17 = false := Nat.testBit_lt_two_pow (by omega)
  have he : meet w 7 = 1 := by
    have hu : meet w 7 ≤ 1 := ht 0 (by decide)
    have hl : 0 < meet w 7 := by
      rw [← meet_coords]
      exact List.countP_pos_iff.mpr ⟨0, by decide, h0⟩
    omega
  have h1 : meet w 56 ≤ 1 := ht 1 (by decide)
  have h2 : meet w 448 ≤ 1 := ht 2 (by decide)
  have h3 : meet w 3584 ≤ 1 := ht 3 (by decide)
  have h4' : meet w 28672 ≤ 1 := ht 4 (by decide)
  rw [meet, Nat.and_self, show List.range 18 = coords 7 ++ coords 56 ++
    coords 448 ++ coords 3584 ++ coords 28672 ++ [15,16,17] by decide +kernel] at h4
  simp only [List.countP_append, meet_coords, List.countP_cons, List.countP_nil,
    h16,h17,he] at h4
  rw [misses, ← List.countP_eq_length_filter]
  simp only [regs,List.countP_cons,List.countP_nil,beq_iff_eq]
  have aux (n : Nat) (hn : n ≤ 1) : (if n = 0 then 1 else 0) = 1-n := by split <;> omega
  rw [aux _ h1, aux _ h2, aux _ h3, aux _ h4']
  simp only [Bool.false_eq_true, ↓reduceIte] at h4
  omega

private theorem covered_total {S : Code} {t : Nat} (h : ∀ w ∈ S, meet w t ≤ 1) :
    S.countP (fun w => meet w t == 1) = total (degree S) (coords t) := by
  induction S with
  | nil =>
    simp only [List.countP_nil]
    induction (coords t) with
    | nil => rfl
    | cons a xs ih => rw [total, ← ih]; rfl
  | cons w S ih =>
    rw [totalCons, meet_coords, List.countP_cons, ih (fun v hv => h v (by simp [hv]))]
    have hm := h w List.mem_cons_self
    simp only [beq_iff_eq]
    split <;> omega

private theorem through_zero {S : Code} (h : Packing S) (h0 : ∀ w ∈ S, w.testBit 0 = true)
    {i : Nat} (hi : i ∈ List.range 16) (hne : 0 ≠ i) : degree S i ≤ 1 := by
  have he : link S 0 = S := List.filter_eq_self.mpr h0
  have hb := Marked.pair_bound h.2 (by decide : 0 ∈ List.range 16) hi hne
  rwa [co,he] at hb

/-- At least one of the four blocks must miss each three-point column. -/
theorem column_missed {S : Code} (h : Packing S) (hl : S.length = 4)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) : regs ⊆ S.flatMap misses := by
  intro t ht
  have hh : ∀ w ∈ S, meet w t ≤ 1 := fun w hw => meet_regs (h.1 _ hw) _ ht
  have coords_ok : ∀ t ∈ regs, (coords t).length = 3 ∧
      ∀ i ∈ coords t, i ∈ List.range 16 ∧ 0 ≠ i := by decide +kernel
  obtain ⟨h3, hc⟩ := coords_ok t ht
  have hu : ∀ i ∈ coords t, degree S i ≤ 1 :=
    fun i hi => through_zero h h0 (hc i hi).1 (hc i hi).2
  have H : total (degree S) (coords t) ≤ (coords t).length := by
    clear h3 hc
    generalize coords t = A at *
    induction A with
    | nil => simp [total]
    | cons x A ih =>
      have hx := hu x List.mem_cons_self
      have hA := ih (fun i hi => hu i (List.mem_cons_of_mem _ hi))
      rw [total, List.length_cons]
      omega
  apply Classical.byContradiction
  intro hn
  have hall : S.countP (fun w => meet w t == 1) = S.length := by
    rw [List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_eq_self.mpr
    intro w hw
    have h1 := hh w hw
    have hn0 : meet w t ≠ 0 := by
      intro he
      exact hn (List.mem_flatMap.mpr ⟨w, hw, List.mem_filter.mpr ⟨ht,by simp [he]⟩⟩)
    simp only [beq_iff_eq]
    omega
  rw [← covered_total hh, hall, hl, h3] at H
  omega

/-- Row and column order may be chosen freely. Each recorded list of
omissions has internal order ignored as well. -/
def regular (S : Code) : Prop :=
  ∃ a b c d A B C D : Nat, [a,b,c,d].Perm S ∧ [A,B,C,D].Perm regs ∧
    misses a = [A] ∧ misses b = [B] ∧ misses c = [C] ∧ misses d = [D]

def shared (S : Code) : Prop :=
  ∃ a b c d A B C D : Nat, [a,b,c,d].Perm S ∧ [A,B,C,D].Perm regs ∧
    (misses a).Perm [A,B] ∧ misses b = [A] ∧ misses c = [C] ∧ misses d = [D]

def repeated (S : Code) : Prop :=
  ∃ a b c d A B C D : Nat, [a,b,c,d].Perm S ∧ [A,B,C,D].Perm regs ∧
    (misses a).Perm [A,B] ∧ misses b = [C] ∧ misses c = [C] ∧ misses d = [D]

private theorem perm_regs {A B C D : Nat} (h : regs ⊆ [A,B,C,D]) :
    [A,B,C,D].Perm regs := by
  obtain ⟨r, hr⟩ := extend_perm (by decide : regs.Nodup) h
  have he := hr.length_eq
  simp [regs] at he
  subst r
  simpa using hr.symm

private theorem shared_case {S : Code} {a b c d A B C D : Nat}
    (hp : [a,b,c,d].Perm S) (ha : (misses a).Perm [A,B])
    (hb : misses b = [A]) (hc : misses c = [C]) (hd : misses d = [D])
    (hcov : regs ⊆ S.flatMap misses) : shared S := by
  have hh := hcov.trans (hp.symm.flatMap_right misses).subset
  have hg : regs ⊆ [A,B,C,D] := by
    intro x hx
    have hu := hh hx
    simp only [List.flatMap_cons, List.flatMap_nil, List.mem_append, ha.mem_iff,
      hb,hc,hd] at hu
    simp at hu ⊢
    grind only
  exact ⟨a,b,c,d,A,B,C,D,hp,perm_regs hg,ha,hb,hc,hd⟩

private theorem repeated_case {S : Code} {a b c d A B C D : Nat}
    (hp : [a,b,c,d].Perm S) (ha : (misses a).Perm [A,B])
    (hb : misses b = [C]) (hc : misses c = [C]) (hd : misses d = [D])
    (hcov : regs ⊆ S.flatMap misses) : repeated S := by
  have hh := hcov.trans (hp.symm.flatMap_right misses).subset
  have hg : regs ⊆ [A,B,C,D] := by
    intro x hx
    have hu := hh hx
    simp only [List.flatMap_cons, List.flatMap_nil, List.mem_append, ha.mem_iff,
      hb,hc,hd] at hu
    simp at hu ⊢
    grind only
  exact ⟨a,b,c,d,A,B,C,D,hp,perm_regs hg,ha,hb,hc,hd⟩

private theorem double_row {S : Code} {a b c d A B X Y Z : Nat}
    (hp : [a,b,c,d].Perm S) (ha : misses a = [A,B])
    (hb : misses b = [X]) (hc : misses c = [Y]) (hd : misses d = [Z])
    (hcov : regs ⊆ S.flatMap misses) : shared S ∨ repeated S := by
  have hab : (misses a).Perm [A,B] := ha ▸ List.Perm.refl _
  have hba := hab.trans (List.Perm.swap _ _ _)
  have hcbd : [a,c,b,d].Perm S := ((List.Perm.swap _ _ _).cons _).trans hp
  have hbdc : [a,b,d,c].Perm S := (((List.Perm.swap _ _ _).cons _).cons _).trans hp
  have hdbc : [a,d,b,c].Perm S := ((List.Perm.swap _ _ _).cons _).trans hbdc
  by_cases hAX : A = X
  · subst X; exact .inl (shared_case hp hab hb hc hd hcov)
  by_cases hAY : A = Y
  · subst Y; exact .inl (shared_case hcbd hab hc hb hd hcov)
  by_cases hAZ : A = Z
  · subst Z; exact .inl (shared_case hdbc hab hd hb hc hcov)
  by_cases hBX : B = X
  · subst X; exact .inl (shared_case hp hba hb hc hd hcov)
  by_cases hBY : B = Y
  · subst Y; exact .inl (shared_case hcbd hba hc hb hd hcov)
  by_cases hBZ : B = Z
  · subst Z; exact .inl (shared_case hdbc hba hd hb hc hcov)
  by_cases hXY : X = Y
  · subst Y; exact .inr (repeated_case hp hab hb hc hd hcov)
  by_cases hXZ : X = Z
  · subst Z; exact .inr (repeated_case hbdc hab hb hd hc hcov)
  by_cases hYZ : Y = Z
  · subst Z
    have hcd : [a,c,d,b].Perm S := (((List.Perm.swap _ _ _).cons _).cons _).trans hcbd
    exact .inr (repeated_case hcd hab hc hd hb hcov)
  have hsub : [A,B,X,Y,Z] ⊆ regs := by
    have hs (w : Nat) : misses w ⊆ regs := List.filter_sublist.subset
    have hA := hs a
    have hB := hs b
    have hC := hs c
    have hD := hs d
    rw [ha] at hA
    rw [hb] at hB
    rw [hc] at hC
    rw [hd] at hD
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hA (by simp)
    · exact hA (by simp)
    · exact hB List.mem_cons_self
    · exact hC List.mem_cons_self
    · exact hD List.mem_cons_self
  have hn : (misses a).Nodup := List.Nodup.sublist List.filter_sublist (by decide : regs.Nodup)
  rw [ha] at hn
  have hn' : [A,B,X,Y,Z].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at hn ⊢
    grind only
  obtain ⟨r,hr⟩ := extend_perm hn' hsub
  have he := hr.length_eq
  simp [regs] at he
private theorem special_first {S : Code} (h : Packing S) (hl : S.length = 4)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) :
    ∃ a b c d : Nat, [a,b,c,d].Perm S ∧ ∀ w ∈ [b,c,d], w.testBit 15 = false := by
  obtain ⟨a,L,hp,hL⟩ : ∃ a L, (a::L).Perm S ∧ ∀ w ∈ L, w.testBit 15 = false := by
    by_cases he : ∃ x ∈ S, x.testBit 15 = true
    · obtain ⟨a, ha, hs⟩ := he
      have hp := List.perm_cons_erase ha
      have hu := through_zero h h0 (by decide : 15 ∈ List.range 16) (by decide)
      unfold degree link at hu
      rw [← List.countP_eq_length_filter, hp.countP_eq, List.countP_cons, hs, if_pos rfl] at hu
      have hz : (S.erase a).countP (fun w => w.testBit 15) = 0 := by omega
      exact ⟨a, S.erase a, hp.symm, fun w hw => Bool.eq_false_iff.mpr
        (List.countP_eq_zero.mp hz _ hw)⟩
    · obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil (show S ≠ [] by intro e; simp [e] at hl)
      exact ⟨a,L,.refl _, fun w hw => Bool.eq_false_iff.mpr
        (fun hw' => he ⟨w, List.mem_cons_of_mem _ hw,hw'⟩)⟩
  have he := hp.length_eq.trans hl
  match L with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at he
  | [b,c,d] => exact ⟨a,b,c,d,hp,hL⟩

/-- All four-row stars have one of three row/column incidence shapes:
[A][B][C][D], [AB][A][C][D], or [AB][C][C][D].
These are patterns of missed triples, independent of the particular point
chosen inside each triple. -/
theorem shape_cases {S : Code} (h : Packing S) (hl : S.length = 4)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) : regular S ∨ shared S ∨ repeated S := by
  obtain ⟨a,b,c,d,hp,hL⟩ := special_first h hl h0
  have hc := column_missed h hl h0
  have one : ∀ w ∈ [b,c,d], ∃ t, misses w = [t] := by
    intro w hw
    have hm : w ∈ S := hp.subset (List.mem_cons_of_mem _ hw)
    apply List.length_eq_one_iff.mp
    rw [row_length (h.1 w hm) (h0 w hm), hL w hw]
    rfl
  obtain ⟨X,hb⟩ := one b (by simp)
  obtain ⟨Y,hy⟩ := one c (by simp)
  obtain ⟨Z,hz⟩ := one d (by simp)
  have ha := hp.subset (List.mem_cons_self (a := a))
  have he := row_length (h.1 a ha) (h0 a ha)
  cases hv : a.testBit 15 with
  | false =>
    rw [hv] at he
    obtain ⟨A,hA⟩ := List.length_eq_one_iff.mp he
    have hg : regs ⊆ [A,X,Y,Z] := by
      have hh := hc.trans (hp.symm.flatMap_right misses).subset
      simpa only [List.flatMap_cons, List.flatMap_nil, hA,hb,hy,hz,
        List.cons_append, List.nil_append] using hh
    exact .inl ⟨a,b,c,d,A,X,Y,Z,hp,perm_regs hg,hA,hb,hy,hz⟩
  | true =>
    have h2 : (misses a).length = 2 := by rw [he,hv]; rfl
    obtain ⟨A,B,hAB⟩ : ∃ A B, misses a = [A,B] := by
      generalize misses a = J at *
      match J with
      | [] | [_] | _::_::_::_ => simp at h2
      | [A,B] => exact ⟨A,B,rfl⟩
    exact .inr (double_row hp hAB hb hy hz hc)

#print axioms shape_cases

-- The actual three representatives, in the order used in Witness.reps.
theorem repeated_example : repeated [585,1169,4385,43009] := by
  refine ⟨43009,585,1169,4385,56,448,28672,3584,?_⟩
  decide +kernel

theorem regular_example : regular [585,4241,9249,18689] := by
  refine ⟨585,4241,9249,18689,28672,3584,448,56,?_⟩
  decide +kernel

theorem shared_example : shared [585,4241,9249,35073] := by
  refine ⟨35073,585,4241,9249,28672,56,3584,448,?_⟩
  decide +kernel

/-- A classification obligation split by the shape of the four distinguished
blocks. The eleven other blocks and the actual coordinate assignments
remain quantified. -/
def Handle (P : Code → Prop) : Prop :=
  ∀ S T : Code, Family (S ++ T) → S.length = 4 → T.length = 11 →
    (∀ s ∈ S, s.testBit 0 = true) → (∀ t ∈ T, t.testBit 0 = false) →
    P S → ∃ p R, Reindex p ∧ R ∈ classes ∧ (strip (S ++ T) p).Perm R

theorem by_shape (hr : Handle regular) (hs : Handle shared) (hd : Handle repeated) :
    Classification := by
  apply classification_at_zero
  intro F hF h4
  obtain ⟨S,T,hp,hl,ht,hS,_,h0,hT,_⟩ := split_star hF h4
  have hf : Family (S ++ T) := by
    refine ⟨hp.length_eq.trans hF.1, fun w hw => hF.2.1 w (hp.subset hw), ?_⟩
    exact hp.symm.pairwise hF.2.2 (by
      intro a b hab
      unfold meet at hab ⊢
      rw [Nat.and_comm b a]
      exact hab)
  obtain ⟨p,R,hp',hR,he⟩ : ∃ p R, Reindex p ∧ R ∈ classes ∧
      (strip (S ++ T) p).Perm R := by
    rcases shape_cases hS hl h0 with ha | hb | hc
    · exact hr S T hf hl ht h0 hT ha
    · exact hs S T hf hl ht h0 hT hb
    · exact hd S T hf hl ht h0 hT hc
  exact ⟨p,R,hp',hR,(hp.symm.map (fun x => pack x p)).trans he⟩

#print axioms by_shape
end A18.StarTypes
