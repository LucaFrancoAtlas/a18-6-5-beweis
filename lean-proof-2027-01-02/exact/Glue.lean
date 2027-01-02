import Bounds

namespace Packed
open A18 GroupBound Lanes

/-- No completed configuration is described by the record `m`. -/
def Closed (F : Code) (T : Tables) (m : Nat) : Prop :=
  ∀ G S, Second F G → Residual F G S → ¬ Holds T G m

noncomputable def eqL (a : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec (motive := fun _ => Bool) false
      (fun y ys _ => bif Nat.beq x y then ih ys else false) b) a

theorem eqL_sound {a b : List Nat} (h : eqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons y ys => exact absurd h (by simp [eqL])
  | cons x xs ih => cases b with
    | nil => exact absurd h (by simp [eqL])
    | cons y ys =>
      change (bif Nat.beq x y then eqL xs ys else false) = true at h
      cases hb : Nat.beq x y
      · rw [hb] at h; contradiction
      · rw [hb] at h
        rw [Nat.eq_of_beq_eq_true hb, ih h]

variable {F : Code} {T : Tables}

noncomputable def unitK (T : Tables) (Z : Nat) (Bs A B : List Nat) : Bool :=
  bif checkA 768 T Z A then eqL B Bs else false

theorem unit_sound (hT : Good F T) {Z n code : Nat} {ms Bs : List Nat}
    (hB : ∀ b ∈ Bs, Closed F T b)
    (h : walk T (unitK T Z Bs) n code ms [] [] = true) : ∀ m ∈ ms, Closed F T m := by
  intro m hmm G S hG hS hm
  obtain ⟨A',B',hk,x,hx,hh⟩ := walk_sound hT hG h ⟨m,Or.inl hmm,hm⟩
  cases hc : checkA 768 T Z A'
  · rw [unitK, hc] at hk; contradiction
  · rw [unitK, hc] at hk
    have he := eqL_sound (show eqL B' Bs = true from hk)
    rcases hx with hx | hx
    · exact checkA_sound hT hG (by decide) hc x hx hh
    · exact hB x (he ▸ hx) G S hG hS hh

noncomputable def rootK (Ms A B : List Nat) : Bool := bif eqL A Ms then eqL B [] else false

theorem root_sound (hT : Good F T) {n code : Nat} {Ms : List Nat}
    (hM : ∀ m ∈ Ms, Closed F T m) (h : walk T (rootK Ms) n code [0] [] [] = true) :
    Closed F T 0 := by
  intro G S hG hS hm
  obtain ⟨A',B',hk,x,hx,hh⟩ := walk_sound hT hG h ⟨0,Or.inl List.mem_cons_self,hm⟩
  cases hc : eqL A' Ms
  · rw [rootK, hc] at hk; contradiction
  · rw [rootK, hc] at hk
    have he := eqL_sound (show eqL B' [] = true from hk)
    rcases hx with hx | hx
    · exact hM x (eqL_sound hc ▸ hx) G S hG hS hh
    · rw [he] at hx; simp at hx

theorem rows_sound (hT : Good F T) {L o K Z k : Nat} {B : List Nat}
    (hL : Nat.ble (Nat.add o B.length) L = true)
    (hK : checkK L o K B (List.range 360) = true)
    (hc : checkC L Z k T.D = true) (h : ∀ P ∈ T.ST, checkB L K Z k P = true) :
    ∀ m ∈ B, Closed F T m := by
  intro m hm G S hG hS
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp hm
  have hL' : o + B.length ≤ L := Nat.le_of_ble_eq_true hL
  exact checkB_sound hT hG hS (l := o+l) (by omega)
    (fun t ht => checkK_sound hK (List.mem_range.mpr ht) ht hl) hc h

theorem all_nil {α : Type} {P : α → Prop} : ∀ a ∈ ([] : List α), P a := by simp
theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a)
    (t : ∀ b ∈ l, P b) : ∀ b ∈ a::l, P b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  · exact t b hb
theorem all_join {P : Nat → Prop} {a b : List Nat} (h : ∀ x ∈ a, P x) (k : ∀ x ∈ b, P x) :
    ∀ x ∈ a ++ b, P x := fun x hx => (List.mem_append.mp hx).elim (h x) (k x)
theorem all_left {P : Nat → Prop} {a b : List Nat} (h : ∀ x ∈ a ++ b, P x) : ∀ x ∈ a, P x :=
  fun x hx => h x (List.mem_append_left _ hx)
theorem all_right {P : Nat → Prop} {a b : List Nat} (h : ∀ x ∈ a ++ b, P x) : ∀ x ∈ b, P x :=
  fun x hx => h x (List.mem_append_right _ hx)

/-! Fast checks for the static tables. -/
noncomputable def asc (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun a _ ih k => bif Nat.ble k a then ih (Nat.succ a) else false) l

theorem asc_sound {l : List Nat} {k : Nat} (h : asc l k = true) :
    (∀ a ∈ l, k ≤ a) ∧ l.Nodup := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    change (bif Nat.ble k a then asc l (a+1) else false) = true at h
    cases hb : Nat.ble k a
    · rw [hb] at h; contradiction
    · rw [hb] at h
      obtain ⟨h1,h2⟩ := ih h
      have hk := Nat.le_of_ble_eq_true hb
      refine ⟨?_,?_⟩
      · intro b hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hk
        · have := h1 b hb'; omega
      · exact List.nodup_cons.mpr ⟨fun hm => by have := h1 a hm; omega, h2⟩

/-- Quick form of the group table check. Only primitive operations on numbers. -/
noncomputable def quick (DN D3 D s : Nat) (cs : List Nat) : Bool :=
  allR (fun c =>
    bif Nat.blt c D3 then
      Nat.beq (Nat.land (Nat.mod (Nat.shiftRight DN (Nat.mul 16 c)) 65536) s)
        (Nat.mod (Nat.shiftRight DN (Nat.mul 16 c)) 65536)
    else bif Nat.blt c D then
      Nat.beq (clearBit (Nat.xor (Nat.mod (Nat.shiftRight DN (Nat.mul 16 c)) 65536)
        (Nat.land (Nat.mod (Nat.shiftRight DN (Nat.mul 16 c)) 65536) s))) 0
    else false) cs

noncomputable def quickRow (T : Tables) (r : SRow) : Bool :=
  bif quick T.DN T.D3 T.D r.s r.cs then
    (bif srowOK T ⟨r.s,r.ts,[]⟩ then
      (bif Nat.ble r.cs.length 10000 then asc r.cs 0 else false) else false) else false

theorem quickRow_sound {T : Tables} (h3 : T.D3 ≤ T.D) {r : SRow} (h : quickRow T r = true) :
    srowOK T r = true ∧ r.cs.Nodup := by
  unfold quickRow at h
  cases h1 : quick T.DN T.D3 T.D r.s r.cs
  · simp [h1] at h
  cases h2 : srowOK T ⟨r.s,r.ts,[]⟩
  · simp [h1,h2] at h
  cases h4 : Nat.ble r.cs.length 10000
  · simp [h1,h2,h4] at h
  rw [h1,h2,h4] at h
  refine ⟨?_,(asc_sound h).2⟩
  simp only [srowOK, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
  refine ⟨⟨h2.1.1,Nat.le_of_ble_eq_true h4⟩,?_⟩
  rw [List.all_eq_true]
  intro c hc
  have hq := allR_mem h1 c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  unfold relOK
  cases hb : Nat.blt c T.D3
  · rw [hb] at hq
    cases hd : Nat.blt c T.D
    · rw [hd] at hq; contradiction
    · rw [hd] at hq
      exact ⟨by simpa [Nat.blt_eq] using hd,hq⟩
  · rw [hb] at hq
    have hlt : c < T.D3 := by simpa [Nat.blt_eq] using hb
    refine ⟨Nat.lt_of_lt_of_le hlt h3,?_⟩
    have he : word T.DN c &&& r.s = word T.DN c := Nat.eq_of_beq_eq_true hq
    change Nat.beq (word T.DN c ^^^ (word T.DN c &&& r.s)) 0 = true
    rw [he, Nat.xor_self]; rfl

theorem good_of {F : Code} {T : Tables}
    (h1 : allR (growOK T) T.GT = true) (h2 : asc (T.GT.map GRow.i) 0 = true)
    (h3 : asc (T.GT.map GRow.g) 0 = true) (h4 : eqL (allowed F) (T.GT.map GRow.g) = true)
    (h5 : ∀ P ∈ T.ST, allR (quickRow T) P = true)
    (h6 : eqL (base F) (T.ST.flatten.map SRow.s) = true) (h7 : dictOK T = true)
    (h8 : Nat.ble T.D3 T.D = true) : Good F T := by
  have h5' := fun P hP r hr => quickRow_sound (Nat.le_of_ble_eq_true h8) (allR_mem (h5 P hP) r hr)
  exact ⟨allR_mem h1,(asc_sound h2).2,(asc_sound h3).2,
    fun x hx => eqL_sound h4 ▸ hx, fun P hP r hr => (h5' P hP r hr).1,
    fun P hP r hr => (h5' P hP r hr).2, fun x hx => eqL_sound h6 ▸ hx, h7⟩
end Packed
