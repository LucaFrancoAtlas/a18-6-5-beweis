import A18.Basic

/- A common pair has only sixteen remaining coordinates.
   Its words cut out disjoint triples. -/
namespace A18
open GroupBound

def pack (w : Nat) : List Nat → Nat
  | [] => 0
  | i::p => 2 * pack w p + (if w.testBit i then 1 else 0)

def inside (p : List Nat) (a b : Nat) :=
  p.countP fun i => a.testBit i && b.testBit i

def tail3 (p : List Nat) (w : Nat) := p.filter w.testBit

example : tail3 [2,3,4,5,6,7] 31 ++ tail3 [2,3,4,5,6,7] 227 =
    [2,3,4,5,6,7] := by decide
example : meet 31 227 = 2 := by decide

theorem extend_perm {p q : List Nat} (hn : p.Nodup) (hs : p ⊆ q) :
    ∃ r, (p ++ r).Perm q := by
  induction p generalizing q with
  | nil => exact ⟨q, .refl _⟩
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := List.nodup_cons.mp hn
    have hm := hs (List.mem_cons_self (a := a))
    have ht : p ⊆ q.erase a := by
      intro b hb
      exact (List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr
        (hs (List.mem_cons_of_mem _ hb))
    obtain ⟨r, hr⟩ := ih hp ht
    exact ⟨r, (hr.cons a).trans (List.perm_cons_erase hm).symm⟩

theorem coord_perm {x y : Nat} (hx : x ∈ points) (hy : y ∈ points) (hxy : x ≠ y) :
    ∃ p : List Nat, p.length = 16 ∧ (x::y::p).Perm points := by
  have hm := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
  have hp := ((List.perm_cons_erase hm).cons x).symm.trans (List.perm_cons_erase hx).symm
  have hl := hp.length_eq
  simp [points] at hl
  exact ⟨_,hl,hp⟩

theorem cut {x y : Nat} {p : List Nat} (hp : (x::y::p).Perm points) (a b : Nat) :
    meet a b = inside p a b +
      (if a.testBit y && b.testBit y then 1 else 0) +
      (if a.testBit x && b.testBit x then 1 else 0) := by
  unfold meet
  change points.countP _ = _
  rw [← hp.countP_eq]
  simp only [List.countP_cons, Nat.testBit_and, inside]

theorem cut_self {x y : Nat} {p : List Nat} (hp : (x::y::p).Perm points) (w : Nat) :
    meet w w = (tail3 p w).length + (if w.testBit y then 1 else 0) +
      (if w.testBit x then 1 else 0) := by
  rw [cut hp]; simp [inside, tail3, List.countP_eq_length_filter]

theorem both {C : Code} {x y w : Nat} :
  w ∈ link (link C x) y ↔ (w ∈ C ∧ w.testBit x = true) ∧ w.testBit y = true := by
  simp only [link, List.mem_filter]

theorem triples {C : Code} (h : Valid C) {x y : Nat} {p : List Nat}
    (hp : (x::y::p).Perm points) :
    let L := link (link C x) y
    (∀ w ∈ L, (tail3 p w).length = 3) ∧
    (L.flatMap (tail3 p)).Nodup ∧ (L.flatMap (tail3 p)).length = 3 * L.length ∧
    (L.flatMap (tail3 p)) ⊆ p := by
  let L := link (link C x) y
  have H : ∀ w ∈ L, (tail3 p w).length = 3 := by
    intro w hw
    obtain ⟨⟨hc,ha⟩,hb⟩ := both.mp hw
    have he := cut_self hp w
    rw [(h.1 _ hc).2, ha,hb] at he
    simp at he
    omega
  have hn : p.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp
      (hp.nodup_iff.mpr List.nodup_range)).2).2
  refine ⟨H,?_,?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => hn.sublist List.filter_sublist, ?_⟩
    have hw : L.Pairwise (fun a b => ok a b = true) := (h.2.filter _).filter _
    apply hw.imp_of_mem
    intro a b ha hb hab i hi j hj hij
    subst j
    obtain ⟨⟨_,ax⟩,ay⟩ := both.mp ha
    obtain ⟨⟨_,bx⟩,by'⟩ := both.mp hb
    have he := cut hp a b
    simp [ax,ay,bx,by'] at he
    have hle : meet a b ≤ 2 := of_decide_eq_true hab
    have hz : inside p a b = 0 := by omega
    exact List.countP_eq_zero.mp hz i (List.mem_filter.mp hi).1
      (by simp [(List.mem_filter.mp hi).2,(List.mem_filter.mp hj).2])
  · change (L.flatMap _).length = 3 * L.length
    suffices ∀ K : List Nat, (∀ w ∈ K, (tail3 p w).length = 3) →
        (K.flatMap (tail3 p)).length = 3 * K.length from this L H
    intro K
    induction K with
    | nil => simp
    | cons w K ih =>
      intro he
      simp only [List.flatMap_cons, List.length_append, he w List.mem_cons_self,
        ih (fun u hu => he u (List.mem_cons_of_mem _ hu)), List.length_cons, Nat.mul_succ]
      omega
  · intro i hi
    obtain ⟨_,_,hi⟩ := List.mem_flatMap.mp hi
    exact (List.mem_filter.mp hi).1

theorem co_le5 {C : Code} (h : Valid C) :
    ∀ x ∈ points, ∀ y ∈ points, x ≠ y → co C x y ≤ 5 := by
  intro x hx y hy hxy
  obtain ⟨p,hl,hp⟩ := coord_perm hx hy hxy
  obtain ⟨_,hn,he,hs⟩ := triples h hp
  obtain ⟨r,hr⟩ := extend_perm hn hs
  have hi := hr.length_eq
  rw [List.length_append,he,hl] at hi
  change (link (link C x) y).length ≤ 5
  omega

#print axioms co_le5
end A18
