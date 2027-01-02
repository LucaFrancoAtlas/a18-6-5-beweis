import PivotBase
import A18.Marked
import A18.Search

/-! A bit matrix has sixteen columns, one per point. Rows are numbered
by the input list. The checker may drop a colour on each step by proving
that all its rows use a fixed pair. A binary split asks whether the
packing takes a row containing all four given points. -/
namespace BitCheck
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

theorem split_sound {C k v a b c d : Nat}
    (h : a < b ∧ b < c ∧ c < d ∧ d < 16)
    (yes : Excludes C (k-1) (minus v (many C a b c d)))
    (no : Excludes C k (minus v (every C a b c d))) : Excludes C k v := by
  intro S hs hp hm
  by_cases hh : ∃ w ∈ S, Active C (every C a b c d) w
  · obtain ⟨w,hw,ha⟩ := hh
    obtain ⟨h1,h2⟩ := Search.erase_head hp hw
    apply yes (S.erase w) (by rw [List.length_erase_of_mem hw,hs]) h2
    exact fun y hy => keep_of_not (hm y (List.mem_of_mem_erase hy))
      (fun he => split_clash h ha he (h1 y hy))
  · exact no S hs hp (fun y hy => keep_of_not (hm y hy) (fun he => hh ⟨y,hy,he⟩))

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

theorem check_sound {C f k v code : Nat} (he : check C f k v code = true) :
    Excludes C k v := by
  induction f generalizing k v code with
  | zero => contradiction
  | succ f ih =>
    let a := Nat.mod code 16
    let b := Nat.mod (Nat.shiftRight code 4) 16
    let c := Nat.mod (Nat.shiftRight code 8) 16
    let d := Nat.mod (Nat.shiftRight code 12) 16
    let rest := Nat.shiftRight code (Nat.add 40 (Nat.mod (Nat.shiftRight code 16) 16777216))
    change (bif Nat.beq k 0 then false
       else bif Nat.beq a 0 then
         Nat.beq (v &&& colors C (k-1) (Nat.shiftRight code 8)) v
       else decide (a < b) && decide (b < c) && decide (c < d) &&
         check C f (k-1) (minus v (many C a b c d)) (Nat.shiftRight code 40) &&
         check C f k (minus v (every C a b c d)) rest) = true at he
    simp only [Bool.cond_eq_ite,Nat.beq_eq] at he
    split at he
    · contradiction
    · next hk =>
      split at he
      · exact leaf_sound hk (by rw [← Nat.beq_eq]; exact he)
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at he
        obtain ⟨⟨⟨⟨hab,hbc⟩,hcd⟩,hy⟩,hn⟩ := he
        exact split_sound ⟨hab,hbc,hcd,Nat.mod_lt _ (by decide)⟩ (ih hy) (ih hn)

theorem dead_sound {C k v : Nat} (h : Dead C k v) : Excludes C k v := by
  induction h with
  | eval _ _ he => exact check_sound he
  | branch _ _ _ _ hh _ _ ih1 ih2 => exact split_sound hh.2 ih1 ih2

theorem excluded {C k U : Nat} {V : Code}
    (h : Dead C k U) (hg : good C U V = true) (T : Code) (hl : T.length = k)
    (hp : T.Pairwise Search.compatible) (hs : T ⊆ V) : False :=
  dead_sound h T hl hp (fun w hw => good_active hg w (hs hw))

#print axioms excluded
end BitCheck
namespace BitCheck
-- Two records with masks 3 and 7 share a pair.
def trialC : Nat := 3 + (3 <<< 256) + (2 <<< 512)
example : good trialC 3 [3,7] = true := by decide +kernel
example : good trialC 1 [3,7] = false := by decide +kernel
example : check trialC 1 2 3 0x1000 = true := by decide +kernel
example : check trialC 1 2 3 0x2000 = false := by decide +kernel
example : Excludes trialC 2 3 := check_sound (f := 1) (code := 0x1000) (by decide +kernel)
end BitCheck
