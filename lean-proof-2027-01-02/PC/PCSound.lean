import PCBase
import A18.Marked
import A18.Search

/-! A bit matrix has sixteen columns, one per point. Rows are numbered
by the input list. The checker may drop a colour on each step by proving
that all its rows use a fixed pair. A binary split asks whether the
packing takes a row containing all four given points. -/
namespace PC
open A18 GroupBound

def Accurate (C i w : Nat) : Prop :=
  ∀ j, j < 16 → (col C j).testBit i = w.testBit j

def Active (C v w : Nat) : Prop :=
  ∃ i, v.testBit i = true ∧ Accurate C i w

def Excludes (C k v : Nat) : Prop :=
  ∀ S : Code, S.length = k → S.Pairwise Search.compatible →
    (∀ w ∈ S, Active C v w) → False

theorem good_active {C v : Nat} {V : Code} (h : good C v V = true) :
    ∀ w ∈ V, Active C v w := by
  intro w hw
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
  have hm : (w,i) ∈ V.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
  have ha := List.all_eq_true.mp h (w,i) hm
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ha
  exact ⟨i,ha.1,fun j hj => ha.2 j (List.mem_range.mpr hj)⟩

theorem minus_mem {v w i : Nat} (hv : v.testBit i = true)
    (hw : ¬w.testBit i = true) : (minus v w).testBit i = true := by
  change (v ^^^ (v &&& w)).testBit i = true
  simp [Nat.testBit_and, Nat.testBit_xor, hv,hw]

theorem edge_clash {C x a b : Nat} (ha : Active C (edge C x) a)
    (hb : Active C (edge C x) b) (hab : meet a b ≤ 1) : False := by
  obtain ⟨i,hi,ha⟩ := ha
  obtain ⟨j,hj,hb⟩ := hb
  let u := Nat.mod x 16
  let v := Nat.mod (Nat.shiftRight x 4) 16
  have hu : u < 16 := Nat.mod_lt _ (by decide)
  have hv : v < 16 := Nat.mod_lt _ (by decide)
  have he : edge C x = if u = v then 0 else col C u &&& col C v := by
    simp only [edge, Bool.cond_eq_ite,Nat.beq_eq]
    rfl
  by_cases hn : u = v
  · rw [he,if_pos hn] at hi
    simp at hi
  rw [he,if_neg hn,Nat.testBit_and,ha u hu,ha v hv] at hi
  rw [he,if_neg hn,Nat.testBit_and,hb u hu,hb v hv] at hj
  simp only [Bool.and_eq_true] at hi hj
  exact Marked.distinct hab (List.mem_range.mpr hu) (List.mem_range.mpr hv)
    hn hi.1 hi.2 hj.1 hj.2

theorem colors_bound {C k code : Nat} {S : Code}
    (hp : S.Pairwise Search.compatible)
    (ha : ∀ w ∈ S, Active C (colors C k code) w) : S.length ≤ k := by
  induction k generalizing S code with
  | zero =>
    cases S with
    | nil => exact Nat.le_refl _
    | cons w t =>
      obtain ⟨i,hi,_⟩ := ha w List.mem_cons_self
      change Nat.testBit 0 i = true at hi
      simp at hi
  | succ k ih =>
    have hor : ∀ w ∈ S, Active C (edge C code) w ∨
        Active C (colors C k (Nat.shiftRight code 8)) w := by
      intro w hw
      obtain ⟨i,hi,hai⟩ := ha w hw
      change (edge C code ||| colors C k (Nat.shiftRight code 8)).testBit i = true at hi
      rw [Nat.testBit_or,Bool.or_eq_true] at hi
      exact hi.imp (fun h => ⟨i,h,hai⟩) (fun h => ⟨i,h,hai⟩)
    by_cases h : ∃ w ∈ S, Active C (edge C code) w
    · obtain ⟨w,hw,he⟩ := h
      obtain ⟨h1,h2⟩ := Search.erase_head hp hw
      have hh := ih (code := Nat.shiftRight code 8) h2 (fun t ht =>
        (hor t (List.mem_of_mem_erase ht)).resolve_left
          (fun hc => edge_clash he hc (h1 t ht)))
      rw [List.length_erase_of_mem hw] at hh
      omega
    · have hh := ih (code := Nat.shiftRight code 8) hp (fun t ht =>
        (hor t ht).resolve_left (fun hc => h ⟨_,ht,hc⟩))
      omega

theorem split_clash {C a b c d x y : Nat}
    (h : a < b ∧ b < c ∧ c < d ∧ d < 16)
    (hx : Active C (every C a b c d) x)
    (hy : Active C (many C a b c d) y) (hxy : meet x y ≤ 1) : False := by
  obtain ⟨i,hi,hx⟩ := hx
  obtain ⟨j,hj,hy⟩ := hy
  have ha : a < 16 := by omega
  have hb : b < 16 := by omega
  have hc : c < 16 := by omega
  have hd : d < 16 := h.2.2.2
  change ((col C a &&& col C b) &&& (col C c &&& col C d)).testBit i = true at hi
  change (((col C a &&& col C b) ||| (col C c &&& col C d)) |||
    ((col C a ||| col C b) &&& (col C c ||| col C d))).testBit j = true at hj
  simp only [Nat.testBit_and,Bool.and_eq_true,hx a ha,hx b hb,hx c hc,hx d hd] at hi
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true,
    hy a ha,hy b hb,hy c hc,hy d hd] at hj
  obtain ⟨⟨xa,xb⟩,xc,xd⟩ := hi
  have bad {u v : Nat} (hu : u < 16) (hv : v < 16) (hne : u ≠ v)
      (xu : x.testBit u = true) (xv : x.testBit v = true) :=
    Marked.distinct hxy (List.mem_range.mpr hu) (List.mem_range.mpr hv) hne xu xv
  rcases hj with (⟨ya,yb⟩ | ⟨yc,yd⟩) | ⟨ya | yb, yc | yd⟩
  · exact bad ha hb (by omega) xa xb ya yb
  · exact bad hc hd (by omega) xc xd yc yd
  · exact bad ha hc (by omega) xa xc ya yc
  · exact bad ha hd (by omega) xa xd ya yd
  · exact bad hb hc (by omega) xb xc yb yc
  · exact bad hb hd (by omega) xb xd yb yd

theorem keep_of_not {C v banned w : Nat} (h : Active C v w)
    (he : ¬Active C banned w) : Active C (minus v banned) w := by
  obtain ⟨i,hi,hw⟩ := h
  exact ⟨i,minus_mem hi (fun hb => he ⟨i,hb,hw⟩),hw⟩

theorem leaf_sound {C k v code : Nat} (hk : k ≠ 0)
    (he : (v &&& colors C (k-1) code) = v) : Excludes C k v := by
  intro S hs hp hm
  have H := colors_bound (C := C) (k := k-1) (code := code) hp (by
    intro w hw
    obtain ⟨i,hi,ha⟩ := hm w hw
    have hh := congrArg (fun z : Nat => z.testBit i) he
    simp only [Nat.testBit_and,hi,Bool.true_and] at hh
    exact ⟨i,hh,ha⟩)
  omega

/-- A positive split supplies four coordinates. Weight four and the
16-coordinate bound ensure that they describe the block *exactly*. -/
theorem every_eq_quad {C a b c d w : Nat}
    (h : a < b ∧ b < c ∧ c < d ∧ d < 16)
    (hw : Block w) (hh : Active C (every C a b c d) w) : w = quad a b c d := by
  obtain ⟨i,hi,hx⟩ := hh
  have ha : a < 16 := by omega
  have hb : b < 16 := by omega
  have hc : c < 16 := by omega
  have hd : d < 16 := h.2.2.2
  change ((col C a &&& col C b) &&& (col C c &&& col C d)).testBit i = true at hi
  simp only [Nat.testBit_and,Bool.and_eq_true,hx a ha,hx b hb,hx c hc,hx d hd] at hi
  obtain ⟨⟨wa,wb⟩,wc,wd⟩ := hi
  let L := (List.range 18).filter w.testBit
  have hw4 := hw.2.1
  rw [meet,Nat.and_self,List.countP_eq_length_filter] at hw4
  have hlen : L.length = 4 := hw4
  have hs : [a,b,c,d] ⊆ L := by
    intro x hxm
    apply List.mem_filter.mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxm
    rcases hxm with rfl | rfl | rfl | rfl
    · exact ⟨List.mem_range.mpr (by omega),wa⟩
    · exact ⟨List.mem_range.mpr (by omega),wb⟩
    · exact ⟨List.mem_range.mpr (by omega),wc⟩
    · exact ⟨List.mem_range.mpr (by omega),wd⟩
  have hn : [a,b,c,d].Nodup := by simp [List.nodup_cons]; omega
  obtain ⟨r,hr⟩ := extend_perm hn hs
  have lr := hr.length_eq.trans hlen
  simp at lr
  subst r
  have hp : [a,b,c,d].Perm L := by simpa using hr
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have eq : w.testBit j = true ↔ j ∈ L := by
    constructor
    · intro hj
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,hj⟩
      by_cases hj' : j < 18
      · exact hj'
      · have hbnd : w < 2 ^ j := Nat.lt_of_lt_of_le hw.1
          (Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ j by omega))
        rw [Nat.testBit_lt_two_pow hbnd] at hj
        contradiction
    · exact fun hm => (List.mem_filter.mp hm).2
  rw [eq,← hp.mem_iff]
  change j ∈ [a,b,c,d] ↔ (((1 <<< a) ||| (1 <<< b)) |||
                          ((1 <<< c) ||| (1 <<< d)) : Nat).testBit j = true
  simp only [List.mem_cons,List.not_mem_nil,or_false,Nat.testBit_or,Nat.shiftLeft_eq,
    Nat.one_mul,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  omega

/-- Semantic invariant. The abstract row set can include extra words, as
long as it retains every actual completion. Only the original completion is
required to be a packing. No hypothesis about the accumulator is needed. -/
def Coverage (C : Nat) (fetch : Nat → Code) (k v : Nat) (acc : Code) : Prop :=
  ∀ S : Code, S.length = k → Packing S → (∀ w ∈ S, Active C v w) →
    ∃ i : Nat, (acc ++ S).Perm (fetch i)

theorem split_sound {C k v a b c d : Nat} {fetch : Nat → Code} {acc : Code}
    (h : a < b ∧ b < c ∧ c < d ∧ d < 16)
    (yes : Coverage C fetch (k-1) (minus v (many C a b c d)) (quad a b c d :: acc))
    (no : Coverage C fetch k (minus v (every C a b c d)) acc) :
    Coverage C fetch k v acc := by
  intro S hs hp hm
  by_cases hh : ∃ w ∈ S, Active C (every C a b c d) w
  · obtain ⟨w,hw,ha⟩ := hh
    have eq := every_eq_quad h (hp.1 w hw) ha
    obtain ⟨h1,h2⟩ := Search.erase_head hp.2 hw
    have hc : Packing (S.erase w) :=
      ⟨fun y hy => hp.1 y (List.mem_of_mem_erase hy), h2⟩
    obtain ⟨i,hi⟩ := yes (S.erase w) (by rw [List.length_erase_of_mem hw,hs]) hc
      (fun y hy => keep_of_not (hm y (List.mem_of_mem_erase hy))
        (fun he => split_clash h ha he (h1 y hy)))
    rw [← eq, List.cons_append] at hi
    exact ⟨i, ((List.perm_cons_erase hw).append_left acc).trans (List.perm_middle.trans hi)⟩
  · exact no S hs hp (fun y hy => keep_of_not (hm y hy) (fun he => hh ⟨y,hy,he⟩))

theorem check_sound {C f k v code : Nat} {acc : Code} {fetch : Nat → Code}
    (he : check C f k v code acc fetch = true) : Coverage C fetch k v acc := by
  induction f generalizing k v code acc with
  | zero => contradiction
  | succ f ih =>
    let a := Nat.mod code 16
    let b := Nat.mod (Nat.shiftRight code 4) 16
    let c := Nat.mod (Nat.shiftRight code 8) 16
    let d := Nat.mod (Nat.shiftRight code 12) 16
    let rest := Nat.shiftRight code (Nat.add 40 (Nat.mod (Nat.shiftRight code 16) 16777216))
    change (bif Nat.beq k 0 then decide (acc.Perm (fetch (Nat.mod code 65536)))
       else bif Nat.beq (Nat.mod code 256) 0 then
         Nat.beq (v &&& colors C (k-1) (Nat.shiftRight code 8)) v
       else decide (a < b) && decide (b < c) && decide (c < d) &&
         check C f (k-1) (minus v (many C a b c d)) (Nat.shiftRight code 40)
           (quad a b c d :: acc) fetch &&
         check C f k (minus v (every C a b c d)) rest acc fetch) = true at he
    simp only [Bool.cond_eq_ite,Nat.beq_eq] at he
    split at he
    · next hk =>
      intro S hs _ _
      have hnil := List.length_eq_zero_iff.mp (hs.trans hk)
      rw [hnil,List.append_nil]
      exact ⟨Nat.mod code 65536,of_decide_eq_true he⟩
    · next hk =>
      split at he
      · intro S hs hp hm
        exact False.elim (leaf_sound (C := C) (code := Nat.shiftRight code 8)
          hk (by rw [← Nat.beq_eq]; exact he) S hs hp.2 hm)
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at he
        obtain ⟨⟨⟨⟨hab,hbc⟩,hcd⟩,hy⟩,hn⟩ := he
        exact split_sound ⟨hab,hbc,hcd,Nat.mod_lt _ (by decide)⟩ (ih hy) (ih hn)

theorem closed_tree {C k v : Nat} {fetch : Nat → Code} {acc : Code}
    (h : Covered C fetch k v acc) : Coverage C fetch k v acc := by
  induction h with
  | eval _ _ he => exact check_sound he
  | branch _ _ _ _ hh _ _ ih1 ih2 => exact split_sound hh.2 ih1 ih2

/-- Every solution in the initial row set occurs at a checked index. -/
theorem covered_sound {C k U : Nat} {fetch : Nat → Code} {acc V S : Code}
    (h : Covered C fetch k U acc) (hg : good C U V = true)
    (hb : ∀ w ∈ V, Block w) (hs : S ⊆ V)
    (hp : S.Pairwise Search.compatible) (hl : S.length = k) :
    ∃ i : Nat, (acc ++ S).Perm (fetch i) :=
  closed_tree h S hl ⟨fun w hw => hb w (hs hw),hp⟩ (fun w hw => good_active hg w (hs hw))

#print axioms every_eq_quad
#print axioms covered_sound
end PC
