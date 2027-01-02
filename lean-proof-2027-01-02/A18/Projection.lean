import A18.Stars
import A18.Model
import A18.Hamming

namespace A18
open GroupBound

example : pack 13 [3,0,1,2] = 11 := by decide
example : meet (pack 13 [3,0,1,2]) (pack 9 [3,0,1,2]) = 2 := by decide

theorem pack_lt (a : Nat) (p : List Nat) : pack a p < 2 ^ p.length := by
  induction p with
  | nil => simp [pack]
  | cons i p ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    split <;> omega

theorem pack_meet (a b : Nat) (p : List Nat) (n : Nat) (hn : p.length ≤ n) :
    (List.range n).countP (fun i => (pack a p &&& pack b p).testBit i) = inside p a b := by
  induction p generalizing n with
  | nil => simp [pack,inside]
  | cons i p ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hd (w : Nat) : pack w (i::p) / 2 = pack w p := by
        rw [pack]; split <;> omega
      have hz (w : Nat) : (pack w (i::p)).testBit 0 = w.testBit i := by
        rw [Nat.testBit_zero,pack]
        cases hi : w.testBit i <;> simp <;> omega
      have he := ih n (by simpa using hn)
      simp only [List.range_succ_eq_map, List.countP_cons, List.countP_map,
        Function.comp_def, Nat.testBit_and, Nat.testBit_succ, hz, hd, inside] at *
      rw [he]

theorem projected {p : List Nat} (hp : p.length = 16) (a b : Nat) :
    meet (pack a p) (pack b p) = inside p a b :=
  pack_meet a b p 18 (by omega)

theorem projected_lt {p : List Nat} (hp : p.length = 16) (a : Nat) : pack a p < 65536 := by
  have h := pack_lt a p
  rw [hp] at h
  exact h

theorem distinct_meet {C : Code} (h : Valid C) {a b : Nat} (ha : a ∈ C)
    (hb : b ∈ C) (hne : a ≠ b) : meet a b ≤ 2 := by
  obtain ⟨_,hw,hd⟩ := valid_iff_hamming.mp h
  exact of_decide_eq_true ((ok_iff_dist (hw a ha).2 (hw b hb).2).mpr (hd a ha b hb hne))

structure Frame (C : Code) (x y : Nat) (p : List Nat) : Prop where
  len : p.length = 16
  perm : (x::y::p).Perm points
  triples : ∀ i ∈ List.range 5, ∃ w ∈ link (link C x) y, pack w p = 7 <<< (3*i)

def strip (C : Code) (p : List Nat) := C.map (fun w => pack w p)

theorem Frame.symm {C : Code} {x y : Nat} {p : List Nat}
    (N : Frame C x y p) : Frame C y x p := by
  refine ⟨N.len, (List.Perm.swap _ _ _).trans N.perm, ?_⟩
  intro i hi
  obtain ⟨w, hw, hw'⟩ := N.triples i hi
  obtain ⟨⟨hc,ha⟩,hb⟩ := both.mp hw
  exact ⟨w,both.mpr ⟨⟨hc,hb⟩,ha⟩,hw'⟩

theorem Frame.form {C : Code} {x y : Nat} {p : List Nat}
    (N : Frame C x y p) (a b : Nat) :
    meet a b = meet (pack a p) (pack b p) +
      (if a.testBit y && b.testBit y then 1 else 0) +
      (if a.testBit x && b.testBit x then 1 else 0) := by
  rw [projected N.len]; exact cut N.perm _ _

theorem on_side {w x y : Nat} {C : Code} : w ∈ rest (link C x) y ↔
    (w ∈ C ∧ w.testBit x = true) ∧ w.testBit y = false := by
  simp only [link,rest,List.mem_filter,Bool.not_eq_true']

theorem outside {w x y : Nat} {C : Code} : w ∈ rest (rest C x) y ↔
    (w ∈ C ∧ w.testBit x = false) ∧ w.testBit y = false := by
  simp only [rest,List.mem_filter,Bool.not_eq_true']

theorem side_packing {C : Code} (h : Valid C) {x y : Nat} {p : List Nat}
    (N : Frame C x y p) : Packing (strip (rest (link C x) y) p) := by
  constructor
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    obtain ⟨⟨hc,hx⟩,hy⟩ := on_side.mp ha
    refine ⟨projected_lt N.len a, ?_, ?_⟩
    · have he := N.form a a
      simp only [(h.1 a hc).2,hx,hy,Bool.and_self, Bool.false_eq_true, ↓reduceIte] at he
      omega
    · intro i hi
      obtain ⟨b,hb,hb'⟩ := N.triples i hi
      rw [← hb']
      obtain ⟨⟨hbc,bx⟩,by'⟩ := both.mp hb
      have hd := distinct_meet h hc hbc (by rintro rfl; simp_all)
      have he := N.form a b
      simp [hx,hy,bx,by'] at he
      omega
  · apply List.pairwise_map.mpr
    have H : (rest (link C x) y).Pairwise (fun a b => ok a b = true) :=
      (h.2.filter _).filter _
    apply H.imp_of_mem
    intro a b ha hb hab
    obtain ⟨⟨_,ax⟩,ay⟩ := on_side.mp ha
    obtain ⟨⟨_,bx⟩,by'⟩ := on_side.mp hb
    have hd : meet a b ≤ 2 := of_decide_eq_true hab
    have he := N.form a b
    simp [ax,ay,bx,by'] at he
    omega

theorem projected_pair {C : Code} (h : Valid C) {x y : Nat} {p : List Nat}
    (N : Frame C x y p) {a b : Nat} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) :
    ok (pack a p) (pack b p) = true := by
  have hd := distinct_meet h ha hb hne
  have he := N.form a b
  simp only [ok,decide_eq_true_eq]
  omega

theorem project_all {C : Code} (h : Valid C) {x y : Nat} {p : List Nat}
    (N : Frame C x y p) (hx : (rest (link C x) y).length = 15)
    (hy : (rest (link C y) x).length = 15) (hs : (rest (rest C x) y).length = 35) :
    ∃ F G S, Family F ∧ Partners F G ∧ Residual F G S := by
  refine ⟨strip (rest (link C x) y) p,strip (rest (link C y) x) p,
    strip (rest (rest C x) y) p, ⟨by simpa [strip],side_packing h N⟩,
    ⟨⟨by simpa [strip],side_packing h N.symm⟩,?_⟩, by simpa [strip], ?_, ?_⟩
  · intro g hg f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    obtain ⟨⟨ac,_⟩,ax⟩ := on_side.mp ha
    obtain ⟨⟨bc,bx⟩,_⟩ := on_side.mp hb
    exact projected_pair h N ac bc (by rintro rfl; simp_all)
  · apply List.pairwise_map.mpr
    have H : (rest (rest C x) y).Pairwise (fun a b => ok a b = true) :=
      (h.2.filter _).filter _
    apply H.imp
    intro a b hab
    have hd : meet a b ≤ 2 := of_decide_eq_true hab
    have he := N.form a b
    simp only [ok,decide_eq_true_eq]
    omega
  · intro s hs'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs'
    obtain ⟨⟨ac,ax⟩,ay⟩ := outside.mp ha
    refine ⟨projected_lt N.len a,?_,?_,?_⟩
    · have he := N.form a a
      simpa [ax,ay,(h.1 _ ac).2] using he.symm
    · intro f hf
      rcases List.mem_append.mp hf with ht | ht
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
        obtain ⟨b,hb,he⟩ := N.triples i hi
        rw [← he]
        obtain ⟨⟨bc,bx⟩,_⟩ := both.mp hb
        exact projected_pair h N ac bc (by rintro rfl; simp_all)
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
        obtain ⟨⟨bc,bx⟩,_⟩ := on_side.mp hb
        exact projected_pair h N ac bc (by rintro rfl; simp_all)
    · intro g hg
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
      obtain ⟨⟨bc,by'⟩,_⟩ := on_side.mp hb
      exact projected_pair h N ac bc (by rintro rfl; simp_all)

#print axioms project_all
end A18
