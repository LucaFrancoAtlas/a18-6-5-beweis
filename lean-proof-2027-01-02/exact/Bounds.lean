import Checker

/-! Soundness of the two kinds of leaf bounds, checked side by side. -/
namespace Packed
open A18 GroupBound Lanes

def field (k O : Nat) : Nat := Nat.mul (Nat.sub (Nat.pow 2 k) 1) O

/-- Field `s`, `k` bits wide, in lane `r`. -/
def val (W k M r s : Nat) : Nat := (M >>> (W*r+s)) % 2^k

theorem lane_val {W k L : Nat} (hW : 0 < W) (hk : k ≤ W) (M s : Nat) :
    lane (field k (one W L)) M s = enc W (fun r => val W k M r s) L := lane_eq hW hk M s

theorem val_lt (W k M r s : Nat) : val W k M r s < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem sum_lane {W k L : Nat} (hW : 0 < W) (hk : k ≤ W) (M : Nat) (s : Nat → Nat) (l : List Nat) :
    sumL (fun a => lane (field k (one W L)) M (s a)) l =
      enc W (fun r => sumL (fun a => val W k M r (s a)) l) L :=
  sumL_enc l (fun _ _ => lane_val hW hk M _)

noncomputable def allR {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => bif f a then ih else false) l

theorem allR_mem {α : Type} {f : α → Bool} {l : List α} (h : allR f l = true) :
    ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (bif f a then allR f l else false) = true at h
    cases hf : f a
    · rw [hf] at h; contradiction
    · rw [hf] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hf
      · exact ih h b hb

theorem lift {α : Type} {f : α → Nat} {P : α → Prop} {S : List Nat}
    (h : ∀ s ∈ S, ∃ a, P a ∧ f a = s) : ∃ R : List α, R.map f = S ∧ ∀ a ∈ R, P a := by
  induction S with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons s S ih =>
    obtain ⟨a,ha,he⟩ := h s List.mem_cons_self
    obtain ⟨R,hR,hP⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨a::R,by rw [List.map_cons,hR,he],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hP b hb

/-! ### Kind A: the 15 blocks -/
noncomputable def growLe (H O M Z : Nat) (r : GRow) : Bool :=
  leLanes H
    (Nat.add (Nat.add (sumL (fun p => lane (field 4 O) Z (Nat.mul 4 p)) r.ps)
      (sumL (fun q => lane (field 4 O) Z (Nat.add 420 (Nat.mul 4 q))) r.qs))
      (Nat.mul 16 (sumL (fun p => lane (field 1 O) M (Nat.add 300 p)) r.ps)))
    (Nat.add (lane (field 4 O) Z 484) (Nat.mul 96 (lane (field 1 O) M r.i)))

noncomputable def costA (H O Z : Nat) : Bool :=
  leLanes H (Nat.mul 15 (lane (field 4 O) Z 484))
    (Nat.add (Nat.add (sumL (fun p => lane (field 4 O) Z (Nat.mul 4 p)) (List.range 105))
      (Nat.mul 4 (sumL (fun q => lane (field 4 O) Z (Nat.add 420 (Nat.mul 4 q))) (List.range 16)))) O)

noncomputable def checkA (W : Nat) (T : Tables) (Z : Nat) (A : List Nat) : Bool :=
  let O := one W A.length
  let H := Nat.mul (Nat.pow 2 (Nat.sub W 1)) O
  let M := encL (Nat.pow 2 W) A
  bif costA H O Z then allR (growLe H O M Z) T.GT else false

section
variable {F G S : Code} {T : Tables}

theorem A_lane {W L M Z : Nat} (hW : 765 ≤ W) {r : GRow} (hr : GFacts T r)
    (h : growLe (2^(W-1) * one W L) (one W L) M Z r = true) : ∀ l, l < L →
    val W 4 Z l 484 + 96 * val W 1 M l r.i ≤
      sumL (fun p => val W 4 Z l (4*p)) r.ps + sumL (fun q => val W 4 Z l (420+4*q)) r.qs +
      16 * sumL (fun p => val W 1 M l (300+p)) r.ps := by
  have hW0 : 0 < W := by omega
  have hK : 2^20 ≤ 2^(W-1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold growLe at h
  rw [sum_lane (L := L) hW0 (by omega) Z (fun p => Nat.mul 4 p) r.ps,
    sum_lane (L := L) hW0 (by omega) Z (fun q => Nat.add 420 (Nat.mul 4 q)) r.qs,
    sum_lane (L := L) hW0 (by omega) M (fun p => Nat.add 300 p) r.ps,
    lane_val hW0 (by omega), lane_val hW0 (by omega)] at h
  change leLanes _ (enc W _ L + enc W _ L + 16 * enc W _ L) (enc W _ L + 96 * enc W _ L) = true at h
  rw [enc_mul, enc_mul, enc_add, enc_add, enc_add] at h
  refine leLanes_sound hW0 ?_ ?_ h
  · intro l _
    have h1 := sumL_le (f := fun p => val W 4 Z l (4*p)) (l := r.ps) (k := 15)
      (fun p _ => Nat.le_of_lt_succ (val_lt W 4 Z l (4*p)))
    have h2 := sumL_le (f := fun q => val W 4 Z l (420+4*q)) (l := r.qs) (k := 15)
      (fun p _ => Nat.le_of_lt_succ (val_lt W 4 Z l (420+4*p)))
    have h3 := sumL_le (f := fun p => val W 1 M l (300+p)) (l := r.ps) (k := 1)
      (fun p _ => Nat.le_of_lt_succ (val_lt W 1 M l (300+p)))
    rw [hr.pl] at h1 h3
    have := hr.ql
    generalize 2^(W-1) = K at *
    omega
  · intro l _
    have h1 := val_lt W 4 Z l 484
    have h2 := val_lt W 1 M l r.i
    generalize 2^(W-1) = K at *
    omega

theorem A_cost {W L Z : Nat} (hW : 765 ≤ W) (h : costA (2^(W-1) * one W L) (one W L) Z = true) :
    ∀ l, l < L → sumL (fun p => val W 4 Z l (4*p)) (List.range 105) +
      4 * sumL (fun q => val W 4 Z l (420+4*q)) (List.range 16) + 1 ≤
      15 * val W 4 Z l 484 := by
  have hW0 : 0 < W := by omega
  have hK : 2^20 ≤ 2^(W-1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold costA at h
  rw [sum_lane (L := L) hW0 (by omega) Z (fun p => Nat.mul 4 p) (List.range 105),
    sum_lane (L := L) hW0 (by omega) Z (fun q => Nat.add 420 (Nat.mul 4 q)) (List.range 16),
    lane_val hW0 (by omega)] at h
  change leLanes _ (15 * enc W _ L) (enc W _ L + 4 * enc W _ L + one W L) = true at h
  have h' : leLanes (2^(W-1) * one W L) (enc W (fun r => 15 * val W 4 Z r 484) L)
    (enc W (fun l => sumL (fun p => val W 4 Z l (4*p)) (List.range 105) +
      4 * sumL (fun q => val W 4 Z l (420+4*q)) (List.range 16) + 1) L) = true := by
    rw [← h, enc_mul, enc_mul]
    congr 1
    rw [enc_add]
    conv => rhs; rw [one_eq hW0]
    rw [enc_add]
    rfl
  refine leLanes_sound hW0 ?_ ?_ h'
  · intro l _
    have h1 := val_lt W 4 Z l 484
    generalize 2^(W-1) = K at *
    omega
  · intro l _
    have h1 := sumL_le (f := fun p => val W 4 Z l (4*p)) (l := List.range 105) (k := 15)
      (fun p _ => Nat.le_of_lt_succ (val_lt W 4 Z l (4*p)))
    have h2 := sumL_le (f := fun q => val W 4 Z l (420+4*q)) (l := List.range 16) (k := 15)
      (fun p _ => Nat.le_of_lt_succ (val_lt W 4 Z l (420+4*p)))
    rw [List.length_range] at h1 h2
    generalize 2^(W-1) = K at *
    omega

theorem degree_countP (C : Code) (x : Nat) : degree C x = C.countP (fun w => w.testBit x) := by
  rw [degree, link, List.countP_eq_length_filter]

theorem checkA_sound (hT : Good F T) (hG : Second F G) {W Z : Nat} (hW : 765 ≤ W)
    {A : List Nat} (h : checkA W T Z A = true) : ∀ m ∈ A, ¬ Holds T G m := by
  intro m hm hh
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp hm
  change (bif costA (2^(W-1) * one W A.length) (one W A.length) Z then
    allR (growLe (2^(W-1) * one W A.length) (one W A.length) (encL (2^W) A) Z) T.GT
    else false) = true at h
  cases hc : costA (2^(W-1) * one W A.length) (one W A.length) Z
  · rw [hc] at h; contradiction
  rw [hc] at h
  have hrow := allR_mem h
  have hcost := A_cost hW hc l hl
  obtain ⟨R,hR,hRm⟩ := lift (f := GRow.g) (P := fun r => r ∈ T.GT) (S := G) (by
    intro g hg
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (hT.all (partners_subset hG.part hg))
    exact ⟨r,hr,he⟩)
  have hRG : ∀ r ∈ R, r.g ∈ G := fun r hr => hR ▸ List.mem_map_of_mem hr
  have hlen : R.length = 15 := by rw [← hG.part.1.1, ← hR, List.length_map]
  have bit : ∀ b, b < 765 → val W 1 (encL (2^W) A) l b = ((A[l]'hl).testBit b).toNat :=
    by
    intro b hb
    unfold val
    rw [bit_encL (by omega) hl]
  have low := sumR_ge (k := val W 4 Z l 484) (l := R)
    (f := fun r => sumL (fun p => val W 4 Z l (4*p)) r.ps +
      sumL (fun q => val W 4 Z l (420+4*q)) r.qs) (by
    intro r hr
    have f := gfacts (hT.grow r (hRm r hr))
    have h1 := A_lane hW f (hrow r (hRm r hr)) l hl
    rw [bit r.i (by have := f.i; omega)] at h1
    cases hb : (A[l]'hl).testBit r.i
    · have h0 : sumL (fun p => val W 1 (encL (2^W) A) l (300+p)) r.ps = 0 := by
        apply sumL_zero
        intro p hp
        have hp' := (f.ps p hp).1
        change val W 1 (encL (2^W) A) l (300+p) = 0
        rw [bit _ (by omega)]
        cases hc : (A[l]'hl).testBit (300+p)
        · rfl
        · have := hh.pair p hp' hc r (hRm r hr) (hRG r hr) hp
          rw [hb] at this; contradiction
      rw [h0] at h1
      change _ ≤ sumL (fun p => val W 4 Z l (4*p)) r.ps + sumL (fun q => val W 4 Z l (420+4*q)) r.qs
      omega
    · have h6 := sumL_le (f := fun p => val W 1 (encL (2^W) A) l (300+p)) (l := r.ps) (k := 1)
        (fun p _ => Nat.le_of_lt_succ (val_lt W 1 (encL (2^W) A) l (300+p)))
      rw [f.pl] at h6
      rw [hb] at h1
      simp only [Bool.toNat_true] at h1
      change _ ≤ sumL (fun p => val W 4 Z l (4*p)) r.ps + sumL (fun q => val W 4 Z l (420+4*q)) r.qs
      omega)
  rw [sumR_add, hlen] at low
  have up1 := exchange (f := fun p => val W 4 Z l (4*p)) (cap := fun _ => 1)
    (J := List.range 105) (l := GRow.ps) (R := R) (by
      intro r hr
      have f := gfacts (hT.grow r (hRm r hr))
      exact ⟨f.pn,fun p hp => List.mem_range.mpr (f.ps p hp).1⟩) (by
      intro p _
      apply count_one
      have hp : (R.map GRow.g).Pairwise (fun a b => meet a b ≤ 1) := hR.symm ▸ hG.part.1.2.2
      refine (List.pairwise_map.mp hp).imp_of_mem ?_
      intro a b ha hb hab hc
      simp only [decide_eq_true_eq] at hc
      have fa := (gfacts (hT.grow a (hRm a ha))).ps p hc.1
      have fb := (gfacts (hT.grow b (hRm b hb))).ps p hc.2
      exact Marked.distinct hab (List.mem_range.mpr (px_lt T.PN p))
        (List.mem_range.mpr (py_lt T.PN p)) (by omega) fa.2.2.1 fa.2.2.2.1 fb.2.2.1 fb.2.2.2.1)
  have up2 := exchange (f := fun q => val W 4 Z l (420+4*q)) (cap := fun _ => 4)
    (J := List.range 16) (l := GRow.qs) (R := R) (by
      intro r hr
      have f := gfacts (hT.grow r (hRm r hr))
      exact ⟨f.qn,fun q hq => List.mem_range.mpr (f.qs q hq).1⟩) (by
      intro q hq
      have hd := hG.deg q (List.mem_range.mp hq)
      rw [degree_countP, ← hR, List.countP_map] at hd
      refine Nat.le_trans (List.countP_mono_left ?_) hd
      intro r hr hqr
      exact ((gfacts (hT.grow r (hRm r hr))).qs q (of_decide_eq_true hqr)).2)
  have e1 : ∀ L : List Nat, sumL (fun j => 1 * val W 4 Z l (4*j)) L =
      sumL (fun p => val W 4 Z l (4*p)) L := by intro L; simp
  have e2 : ∀ L : List Nat, sumL (fun j => 4 * val W 4 Z l (420+4*j)) L =
      4 * sumL (fun p => val W 4 Z l (420+4*p)) L := by
    intro L; induction L with
    | nil => rfl
    | cons a L ih => simp only [sumL_cons, ih]; omega
  rw [e1] at up1
  rw [e2] at up2
  omega

/-! ### Kind B: the 35 residual words. Data are stored group by group, in lanes of 16 bits. -/
def zpos (L c : Nat) : Nat := Nat.add (Nat.mul (Nat.mul 16 L) (Nat.div c 8)) (Nat.mul 2 (Nat.mod c 8))
def kpos (L t : Nat) : Nat := Nat.add (Nat.mul (Nat.mul 16 L) (Nat.div t 16)) (Nat.mod t 16)

noncomputable def srowLe (L H O K Z h : Nat) (r : SRow) : Bool :=
  leLanes H
    (Nat.add (sumL (fun c => lane (field 2 O) Z (zpos L c)) r.cs)
      (Nat.mul 16 (sumL (fun t => lane (field 1 O) K (kpos L t)) r.ts)))
    (lane (field 4 O) h 0)

noncomputable def costB (L H O Z h D : Nat) : Bool :=
  leLanes H (Nat.mul 35 (lane (field 4 O) h 0))
    (Nat.add (sumL (fun c => lane (field 2 O) Z (zpos L c)) (List.range D)) O)

/-- One portion `P` of the words, for all `L` records. -/
noncomputable def checkB (L K Z h : Nat) (P : List SRow) : Bool :=
  allR (srowLe L (Nat.mul 32768 (one 16 L)) (one 16 L) K Z h) P

noncomputable def checkC (L Z h D : Nat) : Bool :=
  costB L (Nat.mul 32768 (one 16 L)) (one 16 L) Z h D

/-- The triple bits `K` in the lanes from `o` on are those of the records `B`. -/
noncomputable def checkK (L o K : Nat) (B ts : List Nat) : Bool :=
  allR (fun t => Nat.beq (lane (field 1 (one 16 B.length)) K (Nat.add (Nat.mul 16 o) (kpos L t)))
    (Nat.mod (lane (field 1 (one (Nat.add (Nat.add (Nat.mul 16 B.length) 784) 16) B.length))
      (encL (Nat.pow 2 (Nat.add (Nat.add (Nat.mul 16 B.length) 784) 16)) B) (Nat.add 405 t))
      (Nat.sub (Nat.pow 2 (Nat.add (Nat.mul 16 B.length) 784)) 1))) ts

theorem checkK_sound {L o K : Nat} {B ts : List Nat} (h : checkK L o K B ts = true) {t l : Nat}
    (ht : t ∈ ts) (h360 : t < 360) (hl : l < B.length) :
    val 16 1 K (o+l) (kpos L t) = ((B[l]'hl).testBit (405+t)).toNat := by
  have h1 := Nat.eq_of_beq_eq_true (allR_mem h t ht)
  rw [lane_val (by decide) (by decide)] at h1
  change _ = lane (field 1 (one (16*B.length+784+16) B.length))
    (encL (2^(16*B.length+784+16)) B) (405+t) % (2^(16*B.length+784)-1) at h1
  rw [lane_val (by omega) (by omega), enc_mod (fun r _ => by
    have := val_lt (16*B.length+784+16) 1 (encL (2^(16*B.length+784+16)) B) r (405+t); omega)
    (by omega)] at h1
  have h2 := congrArg (fun z : Nat => z.testBit (16*l+0)) h1
  simp only at h2
  have small : ∀ W M r s, val W 1 M r s < 2^16 := fun W M r s =>
    Nat.lt_of_lt_of_le (val_lt W 1 M r s) (by decide)
  rw [testBit_enc (fun r _ => small _ _ r _) (by decide),
    testBit_enc (fun r _ => small _ _ r _) (by decide)] at h2
  simp only [hl, decide_true, Bool.true_and] at h2
  have e : val (16*B.length+784+16) 1 (encL (2^(16*B.length+784+16)) B) l (405+t) =
      ((B[l]'hl).testBit (405+t)).toNat := by
    unfold val; rw [bit_encL (by omega) hl]
  have e' : val 16 1 K l (Nat.add (Nat.mul 16 o) (kpos L t)) = val 16 1 K (o+l) (kpos L t) := by
    unfold val
    have : 16*l + Nat.add (Nat.mul 16 o) (kpos L t) = 16*(o+l) + kpos L t := by
      change 16*l + (16*o + kpos L t) = _; omega
    rw [this]
  rw [e, e'] at h2
  have b1 := val_lt 16 1 K (o+l) (kpos L t)
  rcases (show val 16 1 K (o+l) (kpos L t) = 0 ∨ val 16 1 K (o+l) (kpos L t) = 1 by omega)
    with h3 | h3 <;> rw [h3] at h2 ⊢ <;> cases hb : (B[l]'hl).testBit (405+t) <;> simp_all

theorem B_lane {L K Z h : Nat} {r : SRow} (h1 : r.ts.length ≤ 100)
    (h2 : r.cs.length ≤ 10000)
    (hh : srowLe L (32768 * one 16 L) (one 16 L) K Z h r = true) : ∀ l, l < L →
    val 16 4 h l 0 ≤ sumL (fun c => val 16 2 Z l (zpos L c)) r.cs +
      16 * sumL (fun t => val 16 1 K l (kpos L t)) r.ts := by
  have hW0 : 0 < 16 := by decide
  unfold srowLe at hh
  rw [sum_lane (L := L) hW0 (by decide) Z (fun c => zpos L c) r.cs,
    sum_lane (L := L) hW0 (by decide) K (fun t => kpos L t) r.ts,
    lane_val hW0 (by decide)] at hh
  change leLanes (2^(16-1) * one 16 L) (enc 16 _ L + 16 * enc 16 _ L) (enc 16 _ L) = true at hh
  rw [enc_mul, enc_add] at hh
  refine leLanes_sound hW0 ?_ ?_ hh
  · intro l _
    have h3 := sumL_le (f := fun c => val 16 2 Z l (zpos L c)) (l := r.cs) (k := 3)
      (fun p _ => Nat.le_of_lt_succ (val_lt 16 2 Z l (zpos L p)))
    have h4 := sumL_le (f := fun t => val 16 1 K l (kpos L t)) (l := r.ts) (k := 1)
      (fun p _ => Nat.le_of_lt_succ (val_lt 16 1 K l (kpos L p)))
    change _ < 32768
    omega
  · intro l _
    have h3 := val_lt 16 4 h l 0
    change val 16 4 h l 0 ≤ 32768
    omega

theorem B_cost {L Z h D : Nat} (hD : D ≤ 10000)
    (hh : costB L (32768 * one 16 L) (one 16 L) Z h D = true) : ∀ l, l < L →
    sumL (fun c => val 16 2 Z l (zpos L c)) (List.range D) + 1 ≤ 35 * val 16 4 h l 0 := by
  have hW0 : 0 < 16 := by decide
  unfold costB at hh
  rw [sum_lane (L := L) hW0 (by decide) Z (fun c => zpos L c) (List.range D),
    lane_val hW0 (by decide)] at hh
  change leLanes (2^(16-1) * one 16 L) (35 * enc 16 _ L) (enc 16 _ L + one 16 L) = true at hh
  have h' : leLanes (2^(16-1) * one 16 L) (enc 16 (fun r => 35 * val 16 4 h r 0) L)
    (enc 16 (fun l => sumL (fun c => val 16 2 Z l (zpos L c)) (List.range D) + 1) L) = true := by
    rw [← hh, enc_mul]
    congr 1
    conv => rhs; rw [one_eq hW0]
    rw [enc_add]
  refine leLanes_sound hW0 ?_ ?_ h'
  · intro l _
    have h1 := val_lt 16 4 h l 0
    change _ < 32768
    omega
  · intro l _
    have h1 := sumL_le (f := fun c => val 16 2 Z l (zpos L c)) (l := List.range D) (k := 3)
      (fun p _ => Nat.le_of_lt_succ (val_lt 16 2 Z l (zpos L p)))
    rw [List.length_range] at h1
    change _ ≤ 32768
    omega

theorem countP_or3 {l : List Nat} {a b c d : Nat → Bool}
    (h : ∀ i, a i = true → b i = true ∨ c i = true ∨ d i = true) :
    l.countP a ≤ l.countP b + l.countP c + l.countP d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons]
    have := h x
    cases ha : a x <;> cases hb : b x <;> cases hc : c x <;> cases hd : d x <;>
      simp_all <;> omega

theorem missing_bit (w s i : Nat) :
    (w ^^^ (w &&& s)).testBit i = (w.testBit i && !s.testBit i) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases w.testBit i <;> cases s.testBit i <;> rfl

theorem meet_le_missing (w a b : Nat) : meet w w ≤ meet a b +
    lowCount 18 (w ^^^ (w &&& a)) + lowCount 18 (w ^^^ (w &&& b)) := by
  unfold meet lowCount
  apply countP_or3
  intro i hi
  simp only [Nat.testBit_and, missing_bit] at hi ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem ok_le {a b : Nat} (h : ok a b = true) : meet a b ≤ 2 := of_decide_eq_true h

/-- Two compatible words are never in the same group. -/
theorem clash (hd : dictOK T = true) {c a b : Nat} (hc : c < T.D)
    (ha : relOK T a c = true) (hb : relOK T b c = true) : ¬ ok a b = true := by
  intro hab
  have hab := ok_le hab
  simp only [dictOK, Bool.and_eq_true, List.all_eq_true] at hd
  have hw := hd.2 c (List.mem_range.mpr hc)
  rw [fastMeet_eq] at hw
  have hm := meet_le_missing (word T.DN c) a b
  simp only [relOK] at ha hb
  by_cases h3 : c < T.D3
  · have h3' : Nat.blt c T.D3 = true := by simpa [Nat.blt_eq] using h3
    rw [h3'] at ha hb hw
    simp only [cond_true] at ha hb hw
    rw [Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb,
      (lowCount_zero (by decide)).mpr rfl] at hm
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hw
    omega
  · have h3' : Nat.blt c T.D3 = false := by
      cases h : Nat.blt c T.D3
      · rfl
      · exact absurd (by simpa [Nat.blt_eq] using h) h3
    rw [h3'] at ha hb hw
    simp only [cond_false] at ha hb hw
    have one : ∀ y, clearBit y = 0 → lowCount 18 y ≤ 1 := by
      intro y hy
      have := lowCount_clear 18 y
      rw [hy, (lowCount_zero (by decide)).mpr rfl] at this
      omega
    have h1 := one _ (Nat.eq_of_beq_eq_true ha)
    have h2 := one _ (Nat.eq_of_beq_eq_true hb)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hw
    omega

theorem shared_triple {w a b : Nat} (ha : w &&& a = w) (hb : w &&& b = w)
    (hw : 2 < meet w w) : ¬ ok a b = true := by
  intro hab
  have hab := ok_le hab
  have hm := meet_le_missing w a b
  rw [ha, hb, Nat.xor_self, (lowCount_zero (by decide)).mpr rfl] at hm
  omega

theorem base_mem {s : Nat} (hs : s ∈ candidates F G) : s ∈ base F := by
  rw [candidates, fitsFast_eq, fits, List.mem_filter] at hs
  exact hs.1

theorem checkB_sound (hT : Good F T) (hG : Second F G) (hS : Residual F G S) {L K Z k m l : Nat}
    (hl : l < L) (hK : ∀ t, t < 360 → val 16 1 K l (kpos L t) = (m.testBit (405+t)).toNat)
    (hc : checkC L Z k T.D = true)
    (h : ∀ P ∈ T.ST, checkB L K Z k P = true) : ¬ Holds T G m := by
  intro hh
  have hD : T.D ≤ 10000 := by
    have := hT.dict
    simp only [dictOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hcost := B_cost hD hc l hl
  obtain ⟨R,hR,hRm⟩ := lift (f := SRow.s) (P := fun r => ∃ P ∈ T.ST, r ∈ P) (S := S) (by
    intro s hs
    obtain ⟨h1,h2,h3,h4⟩ := hS.2.2 s hs
    have hb : s ∈ base F := base_mem (G := G) (mem_candidates.mpr ⟨h1,h2,h3,h4⟩)
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (hT.sall hb)
    obtain ⟨P,hP,hrP⟩ := List.mem_flatten.mp hr
    exact ⟨r,⟨P,hP,hrP⟩,he⟩)
  have hlen : R.length = 35 := by rw [← hS.1, ← hR, List.length_map]
  have hRS : ∀ r ∈ R, r.s ∈ S := fun r hr => hR ▸ List.mem_map_of_mem hr
  have facts : ∀ r ∈ R, r.ts.length ≤ 100 ∧ r.cs.length ≤ 10000 ∧
      (∀ t ∈ r.ts, t < 360 ∧ word T.TN t &&& r.s = word T.TN t ∧
        2 < meet (word T.TN t) (word T.TN t)) ∧
      (∀ c ∈ r.cs, c < T.D ∧ relOK T r.s c = true) := by
    intro r hr
    obtain ⟨P,hP,hrP⟩ := hRm r hr
    have := hT.srow P hP r hrP
    simp only [srowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq,
      fastMeet_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := this
    exact ⟨b,c,fun t ht => ⟨(a t ht).1.1,(a t ht).1.2,by have := (a t ht).2; omega⟩,d⟩
  have low := sumR_ge (k := val 16 4 k l 0) (l := R)
    (f := fun r => sumL (fun c => val 16 2 Z l (zpos L c)) r.cs) (by
    intro r hr
    obtain ⟨P,hP,hrP⟩ := hRm r hr
    obtain ⟨f1,f2,f3,f4⟩ := facts r hr
    have h1 := B_lane f1 f2 (allR_mem (h P hP) r hrP) l hl
    have h0 : sumL (fun t => val 16 1 K l (kpos L t)) r.ts = 0 := by
      apply sumL_zero
      intro t ht
      obtain ⟨t1,t2,t3⟩ := f3 t ht
      change val 16 1 K l (kpos L t) = 0
      rw [hK t t1]
      cases hb : m.testBit (405+t)
      · rfl
      · obtain ⟨g,hg,hgt⟩ := hh.tri t t1 hb
        exact absurd ((hS.2.2 r.s (hRS r hr)).2.2.2 g hg) (shared_triple t2 hgt t3)
    change val 16 4 k l 0 ≤ _ + 16 * sumL (fun t => val 16 1 K l (kpos L t)) r.ts at h1
    rw [h0] at h1
    exact h1)
  rw [hlen] at low
  have up := exchange (f := fun c => val 16 2 Z l (zpos L c)) (cap := fun _ => 1)
    (J := List.range T.D) (l := SRow.cs) (R := R) (by
      intro r hr
      obtain ⟨P,hP,hrP⟩ := hRm r hr
      exact ⟨hT.sn P hP r hrP,fun c hc => List.mem_range.mpr ((facts r hr).2.2.2 c hc).1⟩) (by
      intro c hc
      apply count_one
      have hp : (R.map SRow.s).Pairwise (fun a b => ok a b = true) := hR.symm ▸ hS.2.1
      refine (List.pairwise_map.mp hp).imp_of_mem ?_
      intro a b ha hb hab hcc
      simp only [decide_eq_true_eq] at hcc
      exact clash hT.dict (List.mem_range.mp hc) ((facts a ha).2.2.2 c hcc.1).2
        ((facts b hb).2.2.2 c hcc.2).2 hab)
  have e1 : ∀ J : List Nat, sumL (fun j => 1 * val 16 2 Z l (zpos L j)) J =
      sumL (fun p => val 16 2 Z l (zpos L p)) J := by intro J; simp
  rw [e1] at up
  omega
end
end Packed
