import Lanes
import A18.Exhaustive
import A18.Rows
import A18.Transport
import A18.Saturation

/-! One search tree per class. Every leaf is closed either by a weighted bound on the
15 blocks of the second family (kind A) or by one on the 35 remaining words (kind B).
Leaves are checked side by side, one lane each. The data are untrusted. -/
namespace Packed
open A18 GroupBound Lanes

/-- A block of the second family. `i` is its bit in a record, `ps` its free pairs,
`qs` its points, `ts` its triples. `c` and `d` are derived masks. -/
structure GRow where
  i : Nat
  g : Nat
  ps : List Nat
  qs : List Nat
  ts : List Nat
  c : Nat
  d : Nat

/-- A residual word with its triples `ts` and the numbers `cs` of its groups. -/
structure SRow where
  s : Nat
  ts : List Nat
  cs : List Nat

noncomputable def bits (b : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.lor (Nat.shiftLeft 1 (Nat.add b a)) ih) l

theorem testBit_bits {b n : Nat} {l : List Nat} :
    (bits b l).testBit n = true ↔ ∃ a ∈ l, n = b + a := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    change ((1 <<< (b+a)) ||| bits b l).testBit n = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    constructor
    · rintro (h | ⟨x,hx,h⟩)
      · exact ⟨a,List.mem_cons_self,(of_decide_eq_true h).symm⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,h⟩
    · rintro ⟨x,hx,h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (decide_eq_true h.symm)
      · exact Or.inr ⟨x,hx,h⟩

/-! ### Sums -/
def sumR {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::l => f a + sumR f l

theorem sumR_ge {α : Type} {f : α → Nat} {l : List α} {k : Nat} (h : ∀ a ∈ l, k ≤ f a) :
    k * l.length ≤ sumR f l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [sumR, List.length_cons, Nat.mul_succ]; omega

theorem sumR_add {α : Type} (f g : α → Nat) (l : List α) :
    sumR (fun a => f a + g a) l = sumR f l + sumR g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumR, ih]; omega

theorem sumL_append (f : Nat → Nat) (a b : List Nat) : sumL f (a++b) = sumL f a + sumL f b := by
  induction a with
  | nil => simp
  | cons x a ih => rw [List.cons_append, sumL_cons, sumL_cons, ih]; omega

theorem sumL_perm {f : Nat → Nat} {a b : List Nat} (h : a.Perm b) : sumL f a = sumL f b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [sumL_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sumL_add (f g : Nat → Nat) (l : List Nat) :
    sumL (fun a => f a + g a) l = sumL f l + sumL g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumL_cons, ih]; omega

theorem sumL_mono {f g : Nat → Nat} {l : List Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    sumL f l ≤ sumL g l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [sumL_cons]; omega

theorem sub_sum {f : Nat → Nat} {l J : List Nat} (hn : l.Nodup) (hs : l ⊆ J) :
    sumL f l ≤ sumL (fun j => if j ∈ l then f j else 0) J := by
  obtain ⟨r,hr⟩ := extend_perm hn hs
  rw [← sumL_perm hr, sumL_append]
  have : sumL f l ≤ sumL (fun j => if j ∈ l then f j else 0) l :=
    sumL_mono (fun a ha => by simp [ha])
  omega

/-- Exchange of the two sums. Each `j` is used by at most `cap j` rows. -/
theorem exchange {α : Type} {f cap : Nat → Nat} {J : List Nat} {l : α → List Nat} {R : List α}
    (h : ∀ a ∈ R, (l a).Nodup ∧ l a ⊆ J)
    (hc : ∀ j ∈ J, R.countP (fun a => decide (j ∈ l a)) ≤ cap j) :
    sumR (fun a => sumL f (l a)) R ≤ sumL (fun j => cap j * f j) J := by
  have key : ∀ R : List α, (∀ a ∈ R, (l a).Nodup ∧ l a ⊆ J) →
      sumR (fun a => sumL f (l a)) R ≤
        sumL (fun j => R.countP (fun a => decide (j ∈ l a)) * f j) J := by
    intro R
    induction R with
    | nil => intro _; simp [sumR]
    | cons a R ih =>
      intro h
      have h1 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      obtain ⟨hn,hs⟩ := h a List.mem_cons_self
      have h2 := sub_sum (f := f) hn hs
      have h3 : sumL (fun j => (a::R).countP (fun a => decide (j ∈ l a)) * f j) J =
          sumL (fun j => if j ∈ l a then f j else 0) J +
          sumL (fun j => R.countP (fun a => decide (j ∈ l a)) * f j) J := by
        rw [← sumL_add]
        apply congrArg (fun z => sumL z J)
        funext j
        rw [List.countP_cons]
        by_cases hj : j ∈ l a <;> simp [hj, Nat.add_mul, Nat.add_comm]
      rw [h3, sumR]; omega
  exact Nat.le_trans (key R h) (sumL_mono (fun j hj => Nat.mul_le_mul_right _ (hc j hj)))

theorem count_one {α : Type} {P : α → Bool} {R : List α}
    (h : R.Pairwise (fun a b => ¬(P a = true ∧ P b = true))) : R.countP P ≤ 1 := by
  induction R with
  | nil => simp
  | cons a R ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    rw [List.countP_cons]
    by_cases ha : P a = true
    · have : R.countP P = 0 := List.countP_eq_zero.mpr (fun b hb hp => h1 b hb ⟨ha,hp⟩)
      simp [this, ha]
    · have := ih h2
      simp [ha]; omega

/-! ### Static tables of one class -/
inductive Look
  | leaf (v : List (Nat × Nat))
  | node (l r : Look)

noncomputable def Look.get (t : Look) : Nat → List (Nat × Nat) :=
  Look.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun v _ => v)
    (fun _ _ l r i => bif Nat.beq (Nat.mod i 2) 0 then l (Nat.div i 2) else r (Nat.div i 2)) t

/-- Points of pair number `p`, and triple number `t`, packed in two numbers. -/
def px (PN p : Nat) := Nat.mod (Nat.shiftRight PN (Nat.mul 8 p)) 16
def py (PN p : Nat) := Nat.mod (Nat.shiftRight PN (Nat.add 4 (Nat.mul 8 p))) 16
def word (TN t : Nat) := Nat.mod (Nat.shiftRight TN (Nat.mul 16 t)) 65536

structure Tables where
  GT : List GRow
  look : Look
  ST : List (List SRow)
  PN : Nat
  TN : Nat
  DN : Nat
  D3 : Nat
  D : Nat

noncomputable def growOK (T : Tables) (r : GRow) : Bool :=
  decide (r.i < 300) && decide (r.ps.Nodup) && decide (r.ps.length = 6) &&
  r.ps.all (fun p => decide (p < 105) && decide (px T.PN p < py T.PN p) &&
    r.g.testBit (px T.PN p) && r.g.testBit (py T.PN p) &&
    (T.look.get p).any (fun e => Nat.beq e.1 r.c && Nat.beq e.2 r.d)) &&
  decide (r.qs.Nodup) && r.qs.all (fun q => decide (q < 16) && r.g.testBit q) &&
  decide (r.qs.length ≤ 16) &&
  r.ts.all (fun t => decide (t < 360) && Nat.beq (word T.TN t &&& r.g) (word T.TN t)) &&
  Nat.beq r.c (bits 300 r.ps) && Nat.beq r.d (((1 <<< r.i) ||| r.c) ||| bits 405 r.ts)

def relOK (T : Tables) (s c : Nat) : Bool :=
  let w := word T.DN c
  let y := w ^^^ (w &&& s)
  bif Nat.blt c T.D3 then Nat.beq y 0 else Nat.beq (clearBit y) 0

def srowOK (T : Tables) (r : SRow) : Bool :=
  r.ts.all (fun t => decide (t < 360) && Nat.beq (word T.TN t &&& r.s) (word T.TN t) &&
    !fastMeet 2 (word T.TN t) (word T.TN t)) &&
  decide (r.ts.length ≤ 100) && decide (r.cs.length ≤ 10000) &&
  r.cs.all (fun c => decide (c < T.D) && relOK T r.s c)

def dictOK (T : Tables) : Bool :=
  decide (T.D ≤ 10000) && (List.range T.D).all (fun c =>
    !fastMeet (bif Nat.blt c T.D3 then 2 else 4) (word T.DN c) (word T.DN c))

structure Good (F : Code) (T : Tables) : Prop where
  grow : ∀ r ∈ T.GT, growOK T r = true
  idx : (T.GT.map GRow.i).Nodup
  gs : (T.GT.map GRow.g).Nodup
  all : allowed F ⊆ T.GT.map GRow.g
  srow : ∀ p ∈ T.ST, ∀ r ∈ p, srowOK T r = true
  sn : ∀ p ∈ T.ST, ∀ r ∈ p, r.cs.Nodup
  sall : base F ⊆ T.ST.flatten.map SRow.s
  dict : dictOK T = true

/-! ### Meaning of a record -/
structure Second (F G : Code) : Prop where
  part : Partners F G
  deg : ∀ q, q < 16 → degree G q ≤ 4

structure Holds (T : Tables) (G : Code) (m : Nat) : Prop where
  inn : ∀ r ∈ T.GT, m.testBit r.i = true → r.g ∈ G
  pair : ∀ p, p < 105 → m.testBit (300+p) = true →
    ∀ r ∈ T.GT, r.g ∈ G → p ∈ r.ps → m.testBit r.i = true
  tri : ∀ t, t < 360 → m.testBit (405+t) = true →
    ∃ g ∈ G, word T.TN t &&& g = word T.TN t

theorem holds_zero (T : Tables) (G : Code) : Holds T G 0 :=
  ⟨by simp, by simp, by simp⟩

section
variable {F G : Code} {T : Tables}

structure GFacts (T : Tables) (r : GRow) : Prop where
  i : r.i < 300
  pn : r.ps.Nodup
  pl : r.ps.length = 6
  ps : ∀ p ∈ r.ps, p < 105 ∧ px T.PN p < py T.PN p ∧ r.g.testBit (px T.PN p) = true ∧
    r.g.testBit (py T.PN p) = true ∧ (r.c,r.d) ∈ T.look.get p
  qn : r.qs.Nodup
  qs : ∀ q ∈ r.qs, q < 16 ∧ r.g.testBit q = true
  ql : r.qs.length ≤ 16
  ts : ∀ t ∈ r.ts, t < 360 ∧ word T.TN t &&& r.g = word T.TN t
  c : r.c = bits 300 r.ps
  d : r.d = ((1 <<< r.i) ||| r.c) ||| bits 405 r.ts

theorem gfacts {r : GRow} (h : growOK T r = true) : GFacts T r := by
  simp only [growOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩ := h
  refine ⟨h1,h2,h3,?_,h5,h6,h7,h8,h9,h10⟩
  intro p hp
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,⟨e,he,e1,e2⟩⟩ := h4 p hp
  refine ⟨a,b,c,d,?_⟩
  rw [← e1, ← e2]; exact he

theorem px_lt (PN p : Nat) : px PN p < 16 := Nat.mod_lt _ (by decide)
theorem py_lt (PN p : Nat) : py PN p < 16 := Nat.mod_lt _ (by decide)

/-- Two blocks of the second family that share a pair are the same block. -/
theorem same (hT : Good F T) (hG : Second F G) {r r' : GRow} (hr : r ∈ T.GT) (hr' : r' ∈ T.GT)
    (hg : r.g ∈ G) (hg' : r'.g ∈ G) {p : Nat} (hp : p ∈ r.ps) (hp' : p ∈ r'.ps) : r = r' := by
  have f := (gfacts (hT.grow r hr)).ps p hp
  have f' := (gfacts (hT.grow r' hr')).ps p hp'
  have hgg : r.g = r'.g := by
    refine Classical.byContradiction (fun hne => ?_)
    have hpw := hG.part.1.2.2
    have hm : meet r.g r'.g ≤ 1 := by
      have : ∀ C : Code, C.Pairwise (fun a b => meet a b ≤ 1) → ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
          meet a b ≤ 1 := by
        intro C hC
        induction C with
        | nil => simp
        | cons x C ih =>
          obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hC
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact h1 b hb'
          · exact Search.flip (h1 a ha')
          · exact ih h2 a ha' b hb' hab
      exact this G hpw _ hg _ hg' hne
    exact Marked.distinct hm (List.mem_range.mpr (px_lt T.PN p)) (List.mem_range.mpr (py_lt T.PN p))
      (by omega) f.2.2.1 f.2.2.2.1 f'.2.2.1 f'.2.2.2.1
  have inj : ∀ L : List GRow, (L.map GRow.g).Nodup → ∀ a ∈ L, ∀ b ∈ L, a.g = b.g → a = b := by
    intro L hL
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons, List.nodup_cons] at hL
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (hab ▸ List.mem_map_of_mem hb') hL.1
      · exact absurd (hab ▸ List.mem_map_of_mem ha') hL.1
      · exact ih hL.2 a ha' b hb' hab
  exact inj T.GT hT.gs r hr r' hr' hgg

theorem idx_inj (hT : Good F T) {r r' : GRow} (hr : r ∈ T.GT) (hr' : r' ∈ T.GT)
    (h : r.i = r'.i) : r = r' := by
  have inj : ∀ L : List GRow, (L.map GRow.i).Nodup → ∀ a ∈ L, ∀ b ∈ L, a.i = b.i → a = b := by
    intro L hL
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons, List.nodup_cons] at hL
      intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (hab ▸ List.mem_map_of_mem hb') hL.1
      · exact absurd (hab ▸ List.mem_map_of_mem ha') hL.1
      · exact ih hL.2 a ha' b hb' hab
  exact inj T.GT hT.idx r hr r' hr' h

theorem testBit_one (i n : Nat) : (1 <<< i).testBit n = decide (i = n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

/-- Choosing a block. -/
theorem holds_take (hT : Good F T) (hG : Second F G) {m : Nat} (h : Holds T G m) {r : GRow}
    (hr : r ∈ T.GT) (hg : r.g ∈ G) : Holds T G (m ||| r.d) := by
  have f := gfacts (hT.grow r hr)
  have hd : ∀ n, r.d.testBit n = true ↔
      r.i = n ∨ (∃ a ∈ r.ps, n = 300 + a) ∨ (∃ a ∈ r.ts, n = 405 + a) := by
    intro n
    rw [f.d, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, testBit_one,
      f.c, testBit_bits, testBit_bits, decide_eq_true_eq, or_assoc]
  have hi := f.i
  refine ⟨?_,?_,?_⟩
  · intro r' hr' hb
    have hi' := (gfacts (hT.grow r' hr')).i
    rw [Nat.testBit_or, Bool.or_eq_true, hd] at hb
    rcases hb with hb | hb | ⟨a,_,hb⟩ | ⟨a,_,hb⟩
    · exact h.inn r' hr' hb
    · rw [← idx_inj hT hr hr' hb]; exact hg
    · omega
    · omega
  · intro p hp hb r' hr' hg' hpr
    rw [Nat.testBit_or, Bool.or_eq_true] at hb ⊢
    rw [hd] at hb
    rcases hb with hb | hb | ⟨a,ha,hb⟩ | ⟨a,_,hb⟩
    · exact Or.inl (h.pair p hp hb r' hr' hg' hpr)
    · omega
    · have : a = p := by omega
      subst this
      have := same hT hG hr hr' hg hg' ha hpr
      subst this
      exact Or.inr ((hd _).mpr (Or.inl rfl))
    · omega
  · intro t ht hb
    rw [Nat.testBit_or, Bool.or_eq_true, hd] at hb
    rcases hb with hb | hb | ⟨a,ha,hb⟩ | ⟨a,ha,hb⟩
    · exact h.tri t ht hb
    · omega
    · have := (f.ps a ha).1; omega
    · have : a = t := by omega
      subst this
      exact ⟨r.g,hg,(f.ts a ha).2⟩

/-- No further block uses pair `p`. -/
theorem holds_skip (hT : Good F T) {m p : Nat} (hp : p < 105) (h : Holds T G m)
    (hn : ∀ r ∈ T.GT, r.g ∈ G → p ∈ r.ps → m.testBit r.i = true) :
    Holds T G (m ||| (1 <<< (300+p))) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr hb
    have hi := (gfacts (hT.grow r hr)).i
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · exact h.inn r hr hb
    · omega
  · intro q hq hb r hr hg hqr
    rw [Nat.testBit_or, Bool.or_eq_true] at hb ⊢
    rw [testBit_one, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · exact Or.inl (h.pair q hq hb r hr hg hqr)
    · have : q = p := by omega
      subst this
      exact Or.inl (hn r hr hg hqr)
  · intro t ht hb
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · exact h.tri t ht hb
    · omega

/-! ### The walk -/
noncomputable def push (m skip : Nat) (es : List (Nat × Nat)) (st : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) ((Nat.lor m skip) :: st)
    (fun e _ ih => bif Nat.beq (Nat.land m e.1) 0 then (Nat.lor m e.2) :: ih else ih) es

/-- Bytes of `code`: 0 and 1 are leaves of the two kinds, `p+2` splits at pair `p`. -/
noncomputable def walk (T : Tables) (k : List Nat → List Nat → Bool) (fuel : Nat) :
    Nat → List Nat → List Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat → List Nat → Bool)
    (fun _ st A B => List.rec (motive := fun _ => Bool) (k A B) (fun _ _ _ => false) st)
    (fun _ ih code st A B =>
      List.rec (motive := fun _ => Bool) false (fun m st _ =>
        bif Nat.beq (Nat.mod code 256) 0 then ih (Nat.div code 256) st (m::A) B
        else bif Nat.beq (Nat.mod code 256) 1 then ih (Nat.div code 256) st A (m::B)
        else bif Nat.blt (Nat.mod code 256) 107 then
          ih (Nat.div code 256) (push m (Nat.shiftLeft 1 (Nat.add 298 (Nat.mod code 256)))
            (T.look.get (Nat.sub (Nat.mod code 256) 2)) st) A B
        else false) st) fuel

theorem push_mem {m skip : Nat} {es : List (Nat × Nat)} {st : List Nat} {x : Nat} :
    x ∈ push m skip es st ↔ x ∈ st ∨ x = m ||| skip ∨
      ∃ e ∈ es, m &&& e.1 = 0 ∧ x = m ||| e.2 := by
  induction es with
  | nil =>
    change x ∈ (m ||| skip) :: st ↔ _
    simp [or_comm]
  | cons e es ih =>
    change x ∈ (bif Nat.beq (m &&& e.1) 0 then (m ||| e.2) :: push m skip es st
      else push m skip es st) ↔ _
    by_cases h : m &&& e.1 = 0
    · rw [h]
      change x ∈ (m ||| e.2) :: push m skip es st ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (h1 | h1 | h1 | ⟨e',he,h1⟩)
        · exact Or.inr (Or.inr ⟨e,List.mem_cons_self,h,h1⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨e',List.mem_cons_of_mem _ he,h1⟩)
      · rintro (h1 | h1 | ⟨e',he,h1,h2⟩)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · rcases List.mem_cons.mp he with rfl | he
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inr ⟨e',he,h1,h2⟩))
    · have hb : Nat.beq (m &&& e.1) 0 = false := by
        cases hh : Nat.beq (m &&& e.1) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) h
      rw [hb]
      change x ∈ push m skip es st ↔ _
      rw [ih]
      constructor
      · rintro (h1 | h1 | ⟨e',he,h1⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨e',List.mem_cons_of_mem _ he,h1⟩)
      · rintro (h1 | h1 | ⟨e',he,h1,h2⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · rcases List.mem_cons.mp he with rfl | he
          · exact absurd h1 h
          · exact Or.inr (Or.inr ⟨e',he,h1,h2⟩)

theorem split_holds (hT : Good F T) (hG : Second F G) {m p : Nat} (hp : p < 105)
    (h : Holds T G m) (st : List Nat) :
    ∃ x ∈ push m (1 <<< (300+p)) (T.look.get p) st, Holds T G x := by
  by_cases hc : ∃ r ∈ T.GT, r.g ∈ G ∧ p ∈ r.ps ∧ m.testBit r.i = false
  · obtain ⟨r,hr,hg,hpr,hi⟩ := hc
    have f := gfacts (hT.grow r hr)
    refine ⟨m ||| r.d, push_mem.mpr (Or.inr (Or.inr ⟨(r.c,r.d),(f.ps p hpr).2.2.2.2,?_,rfl⟩)),
      holds_take hT hG h hr hg⟩
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.zero_testBit, Nat.testBit_and]
    cases hm : m.testBit n
    · rfl
    · cases hcn : r.c.testBit n
      · rfl
      · rw [f.c, testBit_bits] at hcn
        obtain ⟨a,ha,rfl⟩ := hcn
        have := h.pair a (f.ps a ha).1 hm r hr hg ha
        rw [hi] at this; contradiction
  · refine ⟨_, push_mem.mpr (Or.inr (Or.inl rfl)), holds_skip hT hp h ?_⟩
    intro r hr hg hpr
    cases hi : m.testBit r.i
    · exact absurd ⟨r,hr,hg,hpr,hi⟩ hc
    · rfl

theorem walk_sound (hT : Good F T) (hG : Second F G) {k : List Nat → List Nat → Bool}
    {fuel code : Nat} {st A B : List Nat} (h : walk T k fuel code st A B = true)
    (hm : ∃ m, (m ∈ st ∨ m ∈ A ∨ m ∈ B) ∧ Holds T G m) :
    ∃ A' B', k A' B' = true ∧ ∃ m, (m ∈ A' ∨ m ∈ B') ∧ Holds T G m := by
  induction fuel generalizing code st A B with
  | zero =>
    cases st with
    | nil => exact ⟨A,B,h,by simpa using hm⟩
    | cons m st => exact absurd h (by simp [walk])
  | succ n ih =>
    cases st with
    | nil => exact absurd h (by simp [walk])
    | cons m st =>
      change (bif Nat.beq (Nat.mod code 256) 0 then walk T k n (Nat.div code 256) st (m::A) B
        else bif Nat.beq (Nat.mod code 256) 1 then walk T k n (Nat.div code 256) st A (m::B)
        else bif Nat.blt (Nat.mod code 256) 107 then
          walk T k n (Nat.div code 256) (push m (Nat.shiftLeft 1 (Nat.add 298 (Nat.mod code 256)))
            (T.look.get (Nat.sub (Nat.mod code 256) 2)) st) A B
        else false) = true at h
      obtain ⟨x,hx,hh⟩ := hm
      simp only [Bool.cond_eq_ite, Nat.beq_eq] at h
      split at h
      · refine ih h ⟨x,?_,hh⟩
        simp only [List.mem_cons] at hx ⊢
        rcases hx with (h1 | h1) | h1 | h1 <;> simp [h1]
      · next h0 =>
        split at h
        · refine ih h ⟨x,?_,hh⟩
          simp only [List.mem_cons] at hx ⊢
          rcases hx with (h1 | h1) | h1 | h1 <;> simp [h1]
        · next h1 =>
          split at h
          · next h2 =>
            have h2' : Nat.mod code 256 < 107 := by
              simpa [Nat.blt_eq] using h2
            rcases hx with hx | hx
            · rcases List.mem_cons.mp hx with rfl | hx
              · have he : Nat.add 298 (Nat.mod code 256) = 300 + (Nat.mod code 256 - 2) := by
                  change 298 + _ = _; omega
                rw [he] at h
                obtain ⟨y,hy,hyh⟩ := split_holds hT hG (p := Nat.mod code 256 - 2)
                  (by omega) hh st
                exact ih h ⟨y,Or.inl hy,hyh⟩
              · exact ih h ⟨x,Or.inl (push_mem.mpr (Or.inl hx)),hh⟩
            · exact ih h ⟨x,Or.inr hx,hh⟩
          · contradiction
end
end Packed
