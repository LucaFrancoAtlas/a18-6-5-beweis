import A18.Basic

/-! Incidence bounds for the 18 coordinates of a constant-weight code.
This step takes the local pair bound and, for the split only, the point
bound as explicit inputs. There is no enumeration in this module. -/
namespace A18
open GroupBound

theorem co_symm (C : Code) (x y : Nat) : co C x y = co C y x := by
  simp only [co, degree, link, List.filter_filter, Bool.and_comm]

theorem rest_length (C : Code) (x : Nat) : (rest C x).length + degree C x = C.length := by
  induction C with
  | nil => rfl
  | cons w C ih =>
    cases h : w.testBit x <;> simp [rest, degree, link, h] at ih ⊢ <;> omega

theorem link_rest (C : Code) (x y : Nat) : link (rest C x) y = rest (link C y) x := by
  simp only [link, rest, List.filter_filter, Bool.and_comm]

theorem co_self (C : Code) (x : Nat) : co C x x = degree C x := by
  simp [co, degree, link, List.filter_filter]

theorem partition_size (C : Code) (x y : Nat) :
    co C x y + (rest (link C x) y).length + (rest (link C y) x).length +
      (rest (rest C x) y).length = C.length := by
  have ha := rest_length C x
  have hb := rest_length (link C x) y
  have hc := rest_length (rest C x) y
  rw [degree, link_rest] at hc
  change _ + co C x y = degree C x at hb
  omega

namespace Incidence

def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => f p + total f ps

theorem totalCons (w : Nat) (C P : List Nat) :
    total (degree (w :: C)) P =
      total (degree C) P + P.countP (fun p => w.testBit p) := by
  induction P with
  | nil => simp [total]
  | cons p P ih =>
    rw [total, ih, total, List.countP_cons]
    cases hb : w.testBit p <;> simp [degree, link, hb] <;> omega

/-- Double counting by rows and by columns. -/
theorem sum5 {C : Code} (h : ∀ w ∈ C, meet w w = 5) :
    total (degree C) points = C.length * 5 := by
  induction C with
  | nil => rfl
  | cons w C ih =>
    have hw := h w List.mem_cons_self
    simp only [meet, Nat.and_self] at hw
    rw [totalCons, ih (fun v hv => h v (by simp [hv])), List.length_cons, Nat.succ_mul]
    exact congrArg (C.length * 5 + ·) hw

/-- Per-column bound M with optional bonus one in each marked column.
The exceptional column x absorbs the excess of its actual value over M. -/
theorem capacity (f : Nat → Nat) (P : List Nat) (g : Nat → Bool) (x M : Nat) (hP : P.Nodup)
    (h : ∀ p ∈ P, x ≠ p → f p ≤ M + (if g p then 1 else 0)) :
    total f P ≤ P.length * M + P.countP g + (if x ∈ P then f x - M else 0) := by
  induction P with
  | nil => simp [total]
  | cons p P ih =>
    obtain ⟨hp,hP⟩ := List.nodup_cons.mp hP
    have hh := ih hP (fun y hy => h y (by simp [hy]))
    rw [total, List.length_cons, Nat.succ_mul, List.countP_cons]
    by_cases hx : x = p
    · subst p
      simp only [hp, ↓reduceIte, List.mem_cons_self] at hh ⊢
      omega
    · have hfp := h p (by simp) hx
      simp only [List.mem_cons, hx, false_or]
      omega

theorem intersects (P : List Nat) (a b : Nat → Bool)
    (hs : P.length < P.countP a + P.countP b) :
    ∃ p ∈ P, a p = true ∧ b p = true := by
  induction P with
  | nil => simp at hs
  | cons p P ih =>
      rw [List.length_cons, List.countP_cons, List.countP_cons] at hs
      by_cases h : a p = true ∧ b p = true
      · exact ⟨p, by simp, h⟩
      · have : P.length < P.countP a + P.countP b := by
          cases ha : a p <;> cases hb : b p <;> simp [ha, hb] at hs h <;> omega
        obtain ⟨q,hq,hw⟩ := ih this
        exact ⟨q, by simp [hq], hw⟩

-- Sanity checks on the smallest tables.
example : total (degree [1]) [0] = 1 := by rw [totalCons]; decide
example : total (degree [1,3]) [0,1] ≤ 3 := by
  apply capacity (degree [1,3]) [0,1] (fun p => decide (p = 1)) 0 0 (by decide)
  decide
example : ∃ p ∈ [0,1], (p == 0) = true ∧ decide (p < 2) = true :=
  intersects [0,1] (· == 0) (fun p => decide (p < 2)) (by decide)

end Incidence

open Incidence

/-- At least eight of the eighteen coordinates must occur twenty times. -/
theorem eight_full {C : Code} (h : Valid C) (hl : C.length = 70)
    (hd : ∀ x ∈ points, degree C x ≤ 20) :
    8 ≤ points.countP (fun y => degree C y == 20) := by
  have H := capacity (degree C) points (fun y => degree C y == 20) 18 19
    List.nodup_range (by
      intro y hy _
      have hmax := hd y hy
      simp only [beq_iff_eq]
      split <;> omega)
  rw [sum5 (C := C) (fun w hw => (h.1 w hw).2), hl, if_neg (by decide : 18 ∉ points),
    show points.length = 18 by rfl] at H
  omega

/-- For a centre x, the incidences on the other seventeen coordinates
give four per word. Each other column contributes at most four, with
one extra precisely for a neighbour of co-degree five. -/
theorem co_excess {C : Code} {x : Nat} (h : Valid C)
    (hc : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → co C x y ≤ 5) (hx : x ∈ points) :
    4 * degree C x ≤ 68 + points.countP (fun y => x != y && co C x y == 5) := by
  have H := capacity (degree (link C x)) points (fun y => x != y && co C x y == 5) x 4
    List.nodup_range (by
      intro y hy hxy
      have hmax := hc x hx y hy hxy
      change co C x y ≤ _
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      split <;> omega)
  have hw : ∀ w ∈ link C x, meet w w = 5 :=
    fun w hw => (h.1 w (List.mem_filter.mp hw).1).2
  rw [sum5 hw, if_pos hx, show points.length = 18 by rfl] at H
  change degree C x * 5 ≤ _ + (co C x x - 4) at H
  rw [co_self] at H
  omega

theorem degree_le21 {C : Code} {x : Nat} (h : Valid C)
    (hc : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → co C x y ≤ 5)
    (hx : x ∈ points) : degree C x ≤ 21 := by
  have H := co_excess h hc hx
  have hb : points.countP (fun y => x != y && co C x y == 5) ≤ points.length :=
    List.countP_le_length
  rw [show points.length = 18 by rfl] at hb
  omega

theorem twelve_co5 {C : Code} {x : Nat} (h : Valid C)
    (hc : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → co C x y ≤ 5)
    (hx : x ∈ points) (hdx : 20 ≤ degree C x) :
    12 ≤ points.countP (fun y => x != y && co C x y == 5) := by
  have H := co_excess h hc hx
  omega

theorem exists_co5 {C : Code} {x : Nat} (h : Valid C)
    (hc : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → co C x y ≤ 5)
    (hx : x ∈ points) (hdx : 20 ≤ degree C x) :
    ∃ y ∈ points, x ≠ y ∧ co C x y = 5 := by
  have hp := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 12)
    (twelve_co5 h hc hx hdx))
  simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using hp

/-- The two centres can be chosen with any prescribed full first centre. -/
theorem second_full {C : Code} {x : Nat} (h : Valid C) (hl : C.length = 70)
    (hd : ∀ x ∈ points, degree C x ≤ 20)
    (hc : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → co C x y ≤ 5)
    (hx : x ∈ points) (hdx : degree C x = 20) :
    ∃ y ∈ points, x ≠ y ∧ co C x y = 5 ∧ degree C y = 20 := by
  have ha := eight_full h hl hd
  have hb := twelve_co5 h hc hx (Nat.le_of_eq hdx.symm)
  obtain ⟨y,hy,hxy,hyf⟩ := intersects points (fun y => x != y && co C x y == 5)
    (fun y => degree C y == 20) (by rw [show points.length = 18 by rfl]; omega)
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hxy hyf
  exact ⟨y,hy,hxy.1,hxy.2,hyf⟩

/-- The 70 words split into 5 common, 15 through each individual
centre and 35 through neither. The lists are filters of the original code. -/
theorem split70 {C : Code} (h : Valid C) (hl : C.length = 70)
    (hd : ∀ x ∈ points, degree C x ≤ 20)
    (hc : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → co C x y ≤ 5) :
    ∃ x ∈ points, ∃ y ∈ points, x ≠ y ∧ degree C x = 20 ∧ degree C y = 20 ∧
      co C x y = 5 ∧ (rest (link C x) y).length = 15 ∧
      (rest (link C y) x).length = 15 ∧ (rest (rest C x) y).length = 35 := by
  obtain ⟨x,hx,hxf⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 8)
    (eight_full h hl hd))
  have hdx := beq_iff_eq.mp hxf
  obtain ⟨y,hy,hxy,h5,hdy⟩ := second_full h hl hd hc hx hdx
  have ha := rest_length (link C x) y
  have hb := rest_length (link C y) x
  change _ + co C x y = degree C x at ha
  change _ + co C y x = degree C y at hb
  rw [co_symm] at hb
  have hs := partition_size C x y
  exact ⟨x,hx,y,hy,hxy,hdx,hdy,h5,by omega,by omega,by omega⟩

#print axioms degree_le21
#print axioms exists_co5
#print axioms split70
end A18
