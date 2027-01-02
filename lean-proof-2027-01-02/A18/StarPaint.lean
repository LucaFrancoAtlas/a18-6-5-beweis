import A18.StarTypes

namespace A18.StarTypes
open GroupBound

private def bits (b : Bool) (n : Nat) := 2 * n + (if b then 1 else 0)

/-- Prefix the column bits by 1,0,0 in low-bit order, then append x. -/
def paint (y : Nat) (cs : List Nat) (x : Nat) : Nat :=
  1 + 8 * (cs.map fun k => k == y).foldr bits x

example : paint 1 [] 0 = 1 := by decide +kernel
example : paint 1 [1,2,1] 0 = 41 := by decide +kernel
example : paint 1 [1,2,1] 1 = 105 := by decide +kernel

private theorem withLast (p : List Nat) (w : Nat) :
    pack w (p ++ [15]) =
      (p.map w.testBit).foldr bits (if w.testBit 15 then 1 else 0) := by
  induction p with
  | nil => simp [pack]
  | cons i p ih =>
    rw [List.cons_append, pack, ih]
    rfl

theorem paint_pack {w x y : Nat} {p cs : List Nat} (h : Block w)
    (h0 : w.testBit 0 = true) (h15 : (misses w).length = 1 + x)
    (hrow : p.map w.testBit = cs.map (fun k => k == y)) :
    pack w ([0,1,2] ++ p ++ [15]) = paint y cs x := by
  have ht : meet w 7 ≤ 1 := h.2.2 0 (by decide)
  rw [← meet_coords, show coords 7 = [0,1,2] by decide +kernel] at ht
  simp only [List.countP_cons, List.countP_nil, h0, if_true] at ht
  have h1 : w.testBit 1 = false := by cases he : w.testBit 1 <;> simp [he] at ht ⊢
  have h2 : w.testBit 2 = false := by cases he : w.testBit 2 <;> simp [he] at ht ⊢
  have hx : (if w.testBit 15 then 1 else 0) = x :=
    Nat.add_left_cancel ((row_length h h0).symm.trans h15)
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  rw [pack, pack, pack, withLast, hrow, hx, h0, h1, h2, paint]
  simp only [Bool.false_eq_true, if_false, if_true]
  exact (by intro a; omega : ∀ a : Nat, 2 * (2 * (2 * a + 0) + 0) + 1 = 1 + 8 * a) _

example : pack 585 ([0,1,2] ++ (List.range' 3 12) ++ [15]) =
    paint 1 [1,2,3,1,2,3,1,2,3,2,3,4] 0 :=
  paint_pack (by unfold Block; decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms paint_pack
end A18.StarTypes
