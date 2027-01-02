/-! Many small numbers in one big number, one per lane of `W` bits. -/
namespace Lanes

/-- `f 0, ..., f (L-1)` in lanes of `W` bits. -/
def enc (W : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | L+1 => enc W f L + f L * 2^(W*L)

theorem enc_add (W : Nat) (f g : Nat → Nat) (L : Nat) :
    enc W f L + enc W g L = enc W (fun r => f r + g r) L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [enc, ← ih, Nat.add_mul]; omega

theorem enc_mul (W k : Nat) (f : Nat → Nat) (L : Nat) :
    k * enc W f L = enc W (fun r => k * f r) L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [enc, ← ih, Nat.mul_add, Nat.mul_assoc]

theorem enc_congr {W : Nat} {f g : Nat → Nat} {L : Nat} (h : ∀ r, r < L → f r = g r) :
    enc W f L = enc W g L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [enc, enc, ih (fun r hr => h r (by omega)), h L (by omega)]

theorem enc_lt {W : Nat} {f : Nat → Nat} {L : Nat} (h : ∀ r, r < L → f r < 2^W) :
    enc W f L < 2^(W*L) := by
  induction L with
  | zero => simp [enc]
  | succ L ih =>
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h L (by omega)
    have h3 : (f L + 1) * 2^(W*L) ≤ 2^W * 2^(W*L) := Nat.mul_le_mul_right _ h2
    rw [enc, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(W*L))]
    rw [Nat.add_mul] at h3
    omega

theorem testBit_enc {W : Nat} {f : Nat → Nat} {L : Nat} (h : ∀ r, r < L → f r < 2^W)
    {r b : Nat} (hb : b < W) :
    (enc W f L).testBit (W*r+b) = (decide (r < L) && (f r).testBit b) := by
  induction L with
  | zero => simp [enc]
  | succ L ih =>
    have h1 := ih (fun r hr => h r (by omega))
    have hl := enc_lt (f := f) (L := L) (W := W) (fun r hr => h r (by omega))
    rw [enc, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hl]
    by_cases hr : r < L
    · have : W*r+b < W*L := by
        have : W*(r+1) ≤ W*L := Nat.mul_le_mul_left _ hr
        rw [Nat.mul_succ] at this; omega
      rw [if_pos this, h1]
      simp [hr, Nat.lt_succ_of_lt hr]
    · have hge : W*L ≤ W*r := Nat.mul_le_mul_left _ (by omega)
      rw [if_neg (by omega)]
      by_cases he : r = L
      · subst he
        simp
      · have hg : W*(L+1) ≤ W*r := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hg
        have : (f L).testBit (W*r+b-W*L) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h L (by omega))
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this]
        have : ¬ r < L+1 := by omega
        simp [this]

/-- Extensionality by lane and position. -/
theorem lane_ext {W a b : Nat} (hW : 0 < W)
    (h : ∀ r i, i < W → a.testBit (W*r+i) = b.testBit (W*r+i)) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro n
  have := h (n/W) (n%W) (Nat.mod_lt _ hW)
  rwa [Nat.div_add_mod] at this

def one (W L : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W L)) 1) (Nat.sub (Nat.pow 2 W) 1)

theorem one_eq {W : Nat} (hW : 0 < W) (L : Nat) : one W L = enc W (fun _ => 1) L := by
  have hp : 2 ≤ 2^W := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^W := Nat.pow_le_pow_right (by decide) hW
  have key : ∀ L, (2^W - 1) * enc W (fun _ => 1) L = 2^(W*L) - 1 := by
    intro L
    induction L with
    | zero => simp [enc]
    | succ L ih =>
      have hq : 0 < 2^(W*L) := Nat.pow_pos (by decide)
      rw [enc, Nat.mul_add, ih, Nat.one_mul, Nat.mul_succ, Nat.pow_add, Nat.sub_mul, Nat.one_mul,
        Nat.mul_comm (2^(W*L))]
      have : 2^(W*L) ≤ 2^W * 2^(W*L) := Nat.le_mul_of_pos_left _ (by omega)
      omega
  change (2^(W*L) - 1) / (2^W - 1) = _
  rw [← key L, Nat.mul_div_cancel_left _ (by omega)]

/-- The field of `k` bits at position `s`, for every lane. `M1` is `(2^k-1)` in each lane. -/
def lane (M1 M s : Nat) : Nat := Nat.land (Nat.shiftRight M s) M1

theorem lane_eq {W k L : Nat} (hW : 0 < W) (hk : k ≤ W) (M s : Nat) :
    lane ((2^k-1) * one W L) M s = enc W (fun r => (M >>> (W*r+s)) % 2^k) L := by
  have hkW : 2^k ≤ 2^W := Nat.pow_le_pow_right (by decide) hk
  have hpos : 0 < 2^k := Nat.pow_pos (by decide)
  rw [one_eq hW, enc_mul]
  apply lane_ext hW
  intro r i hi
  rw [testBit_enc (fun r _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) hkW) hi]
  change ((M >>> s) &&& _).testBit _ = _
  rw [Nat.testBit_and, testBit_enc (fun r _ => by omega) hi, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.mul_one, Nat.testBit_two_pow_sub_one]
  have : s + (W*r+i) = W*r+s+i := by omega
  rw [this]
  cases decide (r < L) <;> cases decide (i < k) <;> simp

/-- `t r ≤ a r` in every lane. -/
def leLanes (H1 a t : Nat) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add a H1) t) H1) H1

theorem leLanes_sound {W L : Nat} (hW : 0 < W) {a t : Nat → Nat}
    (ha : ∀ r, r < L → a r < 2^(W-1)) (ht : ∀ r, r < L → t r ≤ 2^(W-1))
    (h : leLanes (2^(W-1) * one W L) (enc W a L) (enc W t L) = true) :
    ∀ r, r < L → t r ≤ a r := by
  have hpow : 2^W = 2^(W-1) + 2^(W-1) := by
    have : W = (W-1)+1 := by omega
    rw [this, Nat.pow_succ]; simp; omega
  have hq : 0 < 2^(W-1) := Nat.pow_pos (by decide)
  rw [one_eq hW, enc_mul] at h
  have hs : enc W a L + enc W (fun _ => 2^(W-1)*1) L - enc W t L
      = enc W (fun r => a r + 2^(W-1) - t r) L := by
    rw [enc_add]
    have : enc W (fun r => a r + 2^(W-1)*1) L =
        enc W (fun r => a r + 2^(W-1) - t r) L + enc W t L := by
      rw [enc_add]
      apply enc_congr
      intro r hr
      have := ht r hr
      omega
    omega
  have he := Nat.eq_of_beq_eq_true h
  change (enc W a L + enc W (fun _ => 2^(W-1)*1) L - enc W t L) &&&
    enc W (fun _ => 2^(W-1)*1) L = enc W (fun _ => 2^(W-1)*1) L at he
  rw [hs] at he
  intro r hr
  have hb := congrArg (fun z : Nat => z.testBit (W*r+(W-1))) he
  simp only [Nat.testBit_and] at hb
  rw [testBit_enc (fun r hr => by have := ha r hr; omega) (by omega),
    testBit_enc (fun r hr => by omega) (by omega)] at hb
  simp only [hr, decide_true, Bool.true_and, Nat.mul_one, Nat.testBit_two_pow_self,
    Bool.and_true] at hb
  have := Nat.ge_two_pow_of_testBit hb
  have := ht r hr
  omega

/-- A list of records, lowest lane first. -/
noncomputable def encL (B : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (Nat.mod a B) (Nat.mul B ih)) l

theorem testBit_encL {W : Nat} {l : List Nat} {r b : Nat} (hb : b < W) (hr : r < l.length) :
    (encL (2^W) l).testBit (W*r+b) = (l[r]).testBit b := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a l ih =>
    change (a % 2^W + 2^W * encL (2^W) l).testBit _ = _
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    cases r with
    | zero => rw [if_pos (by omega)]; simp [Nat.testBit_mod_two_pow, hb]
    | succ r =>
      rw [if_neg (by rw [Nat.mul_succ]; omega)]
      have : W*(r+1)+b-W = W*r+b := by rw [Nat.mul_succ]; omega
      rw [this, ih (by simpa using hr)]
      simp

/-- One bit of record `r` as a number. -/
theorem bit_encL {W : Nat} {l : List Nat} {r b : Nat} (hb : b < W) (hr : r < l.length) :
    (encL (2^W) l) >>> (W*r+b) % 2^1 = ((l[r]).testBit b).toNat := by
  rw [← testBit_encL hb hr]
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (encL (2^W) l / 2^(W*r+b)) with h | h <;> simp [h]

/-- Sum over a list. -/
noncomputable def sumL (f : Nat → Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (f a) ih) l

@[simp] theorem sumL_nil (f : Nat → Nat) : sumL f [] = 0 := rfl
@[simp] theorem sumL_cons (f : Nat → Nat) (a : Nat) (l : List Nat) :
    sumL f (a::l) = f a + sumL f l := rfl

theorem sumL_enc {W L : Nat} {f : Nat → Nat} {g : Nat → Nat → Nat} (l : List Nat)
    (h : ∀ a ∈ l, f a = enc W (fun r => g r a) L) :
    sumL f l = enc W (fun r => sumL (g r) l) L := by
  induction l with
  | nil =>
    have : ∀ L, enc W (fun _ => 0) L = 0 := by
      intro L; induction L with
      | zero => rfl
      | succ L ih => simp [enc, ih]
    exact (this L).symm
  | cons a l ih =>
    rw [sumL_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), enc_add]
    rfl

theorem sumL_le {f : Nat → Nat} {l : List Nat} {k : Nat} (h : ∀ a ∈ l, f a ≤ k) :
    sumL f l ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [sumL_cons, List.length_cons, Nat.mul_succ]; omega

theorem sumL_zero {f : Nat → Nat} {l : List Nat} (h : ∀ a ∈ l, f a = 0) : sumL f l = 0 := by
  have := sumL_le (f := f) (l := l) (k := 0) (fun a ha => by rw [h a ha]; exact Nat.le_refl _)
  omega

/-- Changing the lane width is one division. -/
theorem enc_narrow (a b : Nat) (f : Nat → Nat) (L : Nat) :
    ∃ q, enc (a+b) f L = enc b f L + (2^a-1) * q := by
  have hp : ∀ L, ∃ q, 2^(a*L) = 1 + (2^a-1) * q := by
    intro L
    have h1 : 0 < 2^a := Nat.pow_pos (by decide)
    induction L with
    | zero => exact ⟨0,by simp⟩
    | succ L ih =>
      obtain ⟨q,hq⟩ := ih
      refine ⟨q * 2^a + 1,?_⟩
      have e : 2^a = (2^a-1) + 1 := by omega
      rw [Nat.mul_succ, Nat.pow_add, hq, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one,
        Nat.mul_assoc]
      omega
  induction L with
  | zero => exact ⟨0,rfl⟩
  | succ L ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨p,hpL⟩ := hp L
    refine ⟨q + f L * 2^(b*L) * p,?_⟩
    rw [enc, enc, hq, Nat.add_mul a b L, Nat.pow_add, hpL, Nat.mul_add, Nat.add_mul, Nat.one_mul,
      Nat.mul_add]
    have : f L * ((2^a-1) * p * 2^(b*L)) = (2^a-1) * (f L * 2^(b*L) * p) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    rw [this]; omega

theorem enc_mod {a b L : Nat} {f : Nat → Nat} (h : ∀ r, r < L → f r < 2^b) (hL : b*L < a) :
    enc (a+b) f L % (2^a-1) = enc b f L := by
  obtain ⟨q,hq⟩ := enc_narrow a b f L
  have h1 := enc_lt h
  have h2 : 2^(b*L) * 2 ≤ 2^a := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hL
  have h3 : 0 < 2^(b*L) := Nat.pow_pos (by decide)
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
end Lanes
