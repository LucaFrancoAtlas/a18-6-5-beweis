import Local71

/-! Count uncovered ordered triples. The five common words of a full
pair cover fifteen of the sixteen other points. At length at least 72
all coordinates would have degree twenty. Every centre then has at least
twelve full pairs but only 32 uncovered ordered triples. Cyclically
counting the choices for the full edge gives 3 × 12 > 32. -/
namespace A18
namespace Count71
open Incidence

theorem total_perm (f : Nat → Nat) {P Q : List Nat} (h : P.Perm Q) :
    total f P = total f Q := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem total_append (f : Nat → Nat) (P Q : List Nat) :
    total f (P ++ Q) = total f P + total f Q := by
  induction P with
  | nil => simp [total]
  | cons x P ih => simp [total, ih, Nat.add_assoc]

theorem total_const {f : Nat → Nat} {P : List Nat} {k : Nat}
    (h : ∀ x ∈ P, f x = k) : total f P = P.length * k := by
  induction P with
  | nil => simp [total]
  | cons x P ih =>
    rw [total, h x List.mem_cons_self, ih (fun y hy => h y (by simp [hy])),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_mono {f g : Nat → Nat} {P : List Nat}
    (h : ∀ x ∈ P, f x ≤ g x) : total f P ≤ total g P := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons x P ih =>
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (by simp [hy])))

theorem total_add (f g : Nat → Nat) (P : List Nat) :
    total (fun x => f x + g x) P = total f P + total g P := by
  induction P with
  | nil => rfl
  | cons x P ih => simp only [total, ih]; omega

theorem total_swap (f : Nat → Nat → Nat) (P Q : List Nat) :
    total (fun x => total (f x) Q) P = total (fun y => total (fun x => f x y) P) Q := by
  induction P with
  | nil =>
    have hz : total (fun _ => 0) Q = 0 := by
      simpa using total_const (P := Q) (f := fun _ => 0) (k := 0) (fun _ _ => rfl)
    exact hz.symm
  | cons x P ih => simp only [total, total_add, ih]

theorem balance {P : List Nat} {f g : Nat → Nat}
    (h : ∀ y ∈ P, f y + 3 * g y = 16) :
    total f P + 3 * total g P = P.length * 16 := by
  induction P with
  | nil => rfl
  | cons y P ih =>
    have hh := h y List.mem_cons_self
    have ht := ih (fun z hz => h z (by simp [hz]))
    rw [total, total, List.length_cons]
    omega

theorem lower_count {f : Nat → Nat} {g : Nat → Bool} {P : List Nat}
    (h : ∀ y ∈ P, g y = true → 1 ≤ f y) :
    P.countP g ≤ total f P := by
  induction P with
  | nil => simp [total]
  | cons y P ih =>
    have hh := h y List.mem_cons_self
    have ht := ih (fun z hz => h z (by simp [hz]))
    rw [total, List.countP_cons]
    split
    · rename_i hgy
      have := hh hgy
      omega
    · omega

/-- Indicator of an uncovered ordered triple of distinct coordinates. -/
def gap (C : Code) (x y z : Nat) : Nat :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ degree (link (link C x) y) z = 0 then 1 else 0

def marked (C : Code) (x y z : Nat) : Nat :=
  if co C x y = 5 then gap C x y z else 0

-- One word covers the triple 012 and leaves 015 uncovered.
example : gap [31] 0 1 2 = 0 ∧ gap [31] 0 1 5 = 1 ∧ gap [31] 0 1 0 = 0 := by decide
example : total (gap [31] 0 1) points = 13 := by decide +kernel

/-- Outside x and y the words of the common link occupy disjoint
triples. Exactly the remaining points yield an uncovered triple. -/
theorem gaps_per_pair {C : Code} (h : Valid C) {x y : Nat} (hx : x ∈ points)
    (hy : y ∈ points) (hxy : x ≠ y) :
    total (gap C x y) points + 3 * co C x y = 16 := by
  obtain ⟨p,hl,hp⟩ := coord_perm hx hy hxy
  let L := link (link C x) y
  let U := L.flatMap (tail3 p)
  obtain ⟨_,hn,he,hs⟩ := triples h hp
  obtain ⟨r,hr⟩ := extend_perm hn hs
  have hp' : (x :: y :: (U ++ r)).Perm points := ((hr.cons y).cons x).trans hp
  obtain ⟨hnx,hnt⟩ := List.nodup_cons.mp (hp'.nodup_iff.mpr List.nodup_range)
  obtain ⟨hny,hnu⟩ := List.nodup_cons.mp hnt
  have hu : total (gap C x y) U = U.length * 0 := by
    apply total_const
    intro z hz
    obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.mp hz
    have hv : w ∈ link L z := List.mem_filter.mpr ⟨hw, (List.mem_filter.mp hzw).2⟩
    have hne : degree L z ≠ 0 := fun h0 => by
      rw [List.length_eq_zero_iff.mp h0] at hv
      contradiction
    simp [gap, show degree (link (link C x) y) z ≠ 0 from hne]
  have hv : total (gap C x y) r = r.length * 1 := by
    apply total_const
    intro z hz
    have hm : z ∈ U ++ r := List.mem_append_right _ hz
    have hxz : x ≠ z := by rintro rfl; exact hnx (List.mem_cons_of_mem _ hm)
    have hyz : y ≠ z := by rintro rfl; exact hny hm
    have h0 : degree (link (link C x) y) z = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w hw
      obtain ⟨hw, hwz⟩ := List.mem_filter.mp hw
      have hzu : z ∈ U :=
        List.mem_flatMap.mpr ⟨w,hw,List.mem_filter.mpr ⟨hr.subset hm,hwz⟩⟩
      exact (List.nodup_append.mp hnu).2.2 z hzu z hz rfl
    simp [gap,hxy,hxz,hyz,h0]
  have hlen := hr.length_eq
  rw [List.length_append, he, hl] at hlen
  change 3 * co C x y + r.length = 16 at hlen
  rw [← total_perm _ hp', total, total, total_append, hu, hv]
  simp [gap]
  omega

theorem gaps_per_centre {C : Code} (h : Valid C) {x : Nat} (hx : x ∈ points)
    (hd : degree C x = 20) :
    total (fun y => total (gap C x y) points) points = 32 := by
  have hp := List.perm_cons_erase hx
  have hl := hp.length_eq
  rw [List.length_cons, show points.length = 18 by rfl] at hl
  have hs : total (co C x) points = degree C x * 5 :=
    sum5 (C := link C x) (fun w hw => (h.1 w (List.mem_filter.mp hw).1).2)
  rw [total_perm _ hp, total, co_self, hd] at hs
  have he := balance (P := points.erase x) (g := co C x)
    (f := fun y => total (gap C x y) points) (by
      intro y hy
      obtain ⟨hne,hm⟩ := List.nodup_range.mem_erase_iff.mp hy
      exact gaps_per_pair h hx hm (Ne.symm hne))
  have hz : total (gap C x x) points = points.length * 0 :=
    total_const (fun _ _ => by simp [gap])
  rw [total_perm _ hp, total, hz]
  omega

theorem marked_per_centre {C : Code} (h : Valid C) {x : Nat} (hx : x ∈ points)
    (hd : degree C x = 20) :
    12 ≤ total (fun y => total (marked C x y) points) points := by
  apply Nat.le_trans (twelve_co5 h (co_le5 h) hx (Nat.le_of_eq hd.symm))
  apply lower_count
  intro y hy hh
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hh
  have he := gaps_per_pair h hx hy hh.1
  rw [hh.2] at he
  have hm : marked C x y = gap C x y := by funext z; simp [marked,hh.2]
  rw [hm]
  omega

theorem all_full {C : Code} (h : Valid C) (hl : 72 ≤ C.length)
    (hd : ∀ x ∈ points, degree C x ≤ 20) : ∀ x ∈ points, degree C x = 20 := by
  have H := capacity (degree C) points (fun y => degree C y == 20) 18 19
    List.nodup_range (by
      intro y hy _
      have hmax := hd y hy
      simp only [beq_iff_eq]
      split <;> omega)
  rw [sum5 (C := C) (fun w hw => (h.1 w hw).2), if_neg (by decide : 18 ∉ points)] at H
  have he : points.countP (fun y => degree C y == 20) = points.length := by
    have hu : points.countP (fun y => degree C y == 20) ≤ points.length :=
      List.countP_le_length
    have hp : points.length = 18 := rfl
    omega
  exact fun x hx => beq_iff_eq.mp (List.countP_eq_length.mp he x hx)

theorem triple_cycle (C : Code) (x y z : Nat) :
    degree (link (link C x) y) z = degree (link (link C y) z) x := by
  simp only [degree, link, List.filter_filter, Bool.and_assoc, Bool.and_comm]

theorem gap_cycle (C : Code) (x y z : Nat) :
    gap C x y z = gap C y z x := by
  unfold gap
  rw [triple_cycle C x y z]
  split <;> split <;> first | rfl | grind

/-- Among the three oriented starting edges of an uncovered triangle,
at most one can have five common words. -/
theorem one_edge (hc : Classification) {C : Code} (h : Valid C)
    (hd : ∀ x ∈ points, degree C x = 20) {x y z : Nat}
    (hx : x ∈ points) (hy : y ∈ points) (hz : z ∈ points) :
    marked C x y z + marked C y z x + marked C z x y ≤ gap C x y z := by
  unfold marked
  rw [← gap_cycle C y z x, ← gap_cycle C x y z]
  by_cases hh : x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ degree (link (link C x) y) z = 0
  · have hg : gap C x y z = 1 := if_pos hh
    rw [hg]
    obtain ⟨hxy,hxz,hyz,h0⟩ := hh
    have h1 := (triple_cycle C x y z).symm.trans h0
    have h2 := (triple_cycle C y z x).symm.trans h1
    have hxy' : co C x y = 5 → co C z x ≤ 4 := by
      rw [co_symm C z x]
      exact fun he => local71 hc h hx hy hz hxy hxz hyz (hd x hx) he h0
    have hyz' : co C y z = 5 → co C x y ≤ 4 := by
      rw [co_symm C x y]
      exact fun he => local71 hc h hy hz hx hyz (Ne.symm hxy) (Ne.symm hxz) (hd y hy) he h1
    have hzx' : co C z x = 5 → co C y z ≤ 4 := by
      rw [co_symm C y z]
      exact fun he => local71 hc h hz hx hy (Ne.symm hxz) (Ne.symm hyz) hxy (hd z hz) he h2
    split <;> split <;> split <;> grind
  · have hg : gap C x y z = 0 := if_neg hh
    simp [hg]

def cube (f : Nat → Nat → Nat → Nat) : Nat :=
  total (fun x => total (fun y => total (f x y) points) points) points

theorem cube_add (f g : Nat → Nat → Nat → Nat) :
    cube (fun x y z => f x y z + g x y z) = cube f + cube g := by
  simp only [cube, total_add]

theorem cube_cycle (f : Nat → Nat → Nat → Nat) :
    cube (fun x y z => f y z x) = cube f := by
  unfold cube
  rw [total_swap (fun x y => total (fun z => f y z x) points) points points]
  apply congrArg (fun g => total g points)
  funext y
  exact total_swap (fun x z => f y z x) points points

theorem cube_bound (hc : Classification) {C : Code} (h : Valid C)
    (hd : ∀ x ∈ points, degree C x = 20) :
    3 * cube (marked C) ≤ cube (gap C) := by
  let f := marked C
  let g := fun x y z => f y z x
  let k := fun x y z => g y z x
  have he : cube (fun x y z => (f x y z + g x y z) + k x y z) ≤ cube (gap C) := by
    exact total_mono fun _ hx => total_mono fun _ hy => total_mono fun _ hz =>
      one_edge hc h hd hx hy hz
  have hg : cube g = cube f := cube_cycle f
  have hk : cube k = cube g := cube_cycle g
  rw [cube_add (fun x y z => f x y z + g x y z) k, cube_add f g, hk, hg] at he
  change 3 * cube f ≤ _
  omega

end Count71

open Count71 Incidence

theorem upper71 (hc : Classification) {C : Code} (h : Valid C) : C.length ≤ 71 := by
  by_cases hl : 72 ≤ C.length
  · have hd := all_full h hl (degree_le20 hc h)
    have hg : cube (gap C) = points.length * 32 :=
      total_const (fun x hx => gaps_per_centre h hx (hd x hx))
    have hm : points.length * 12 ≤ cube (marked C) := by
      have he := total_const (P := points) (f := fun _ => 12) (k := 12) (fun _ _ => rfl)
      rw [← he]
      exact total_mono (fun x hx => marked_per_centre h hx (hd x hx))
    have hb := cube_bound hc h hd
    have hp : points.length = 18 := rfl
    omega
  · omega

theorem binary_upper71 (hc : Classification) (B : List BinaryWord) (hB : BinaryCode B) :
    B.length ≤ 71 := by
  have hu := upper71 hc ((valid_map_iff B).mpr hB)
  rwa [List.length_map] at hu

#print axioms upper71
#print axioms binary_upper71
end A18
