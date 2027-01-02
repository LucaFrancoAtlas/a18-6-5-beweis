import A18.Basic

/-!
Structural merge sort. Both recursive calls have explicit decreasing fuel.
The soundness argument only uses that each sort is a permutation. It does
not rely on the comparator, sortedness, or a claim that the fuel suffices.
-/
namespace A18.Audit

private def combine {α : Type} (le : α → α → Bool) :
    Nat → List α → List α → List α → List α
  | 0, xs, ys, acc => List.reverseAux acc (xs ++ ys)
  | _+1, [], ys, acc => List.reverseAux acc ys
  | _+1, xs, [], acc => List.reverseAux acc xs
  | n+1, x::xs, y::ys, acc =>
    if le x y then combine le n xs (y::ys) (x::acc)
    else combine le n (x::xs) ys (y::acc)

private theorem combine_perm {α : Type} (le : α → α → Bool) (n : Nat)
    (xs ys acc : List α) :
    (combine le n xs ys acc).Perm (acc.reverse ++ (xs ++ ys)) := by
  induction n generalizing xs ys acc with
  | zero => simp [combine, List.reverseAux_eq]
  | succ n ih =>
    match xs, ys with
    | [], ys => simp [combine, List.reverseAux_eq]
    | x::xs, [] => simp [combine, List.reverseAux_eq]
    | x::xs, y::ys =>
      rw [combine]
      split
      · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
          List.cons_append] using ih xs (y::ys) (x::acc)
      · apply (ih (x::xs) ys (y::acc)).trans
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact List.Perm.append_left _ List.perm_middle.symm

private def divide {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | d+1, x::y::xs =>
    let rows := x::y::xs
    let n := rows.length
    let halves := rows.splitAt (n/2)
    combine le n (divide le d halves.1) (divide le d halves.2) []

private theorem divide_perm {α : Type} (le : α → α → Bool) (d : Nat) (xs : List α) :
    (divide le d xs).Perm xs := by
  induction d generalizing xs with
  | zero => exact .refl _
  | succ d ih =>
    match xs with
    | [] => exact .refl _
    | [_] => exact .refl _
    | x::y::xs =>
      rw [divide]
      apply (combine_perm _ _ _ _ []).trans
      simp only [List.reverse_nil, List.nil_append, List.splitAt_eq]
      apply ((ih _).append (ih _)).trans
      rw [List.take_append_drop]

private def orderedRow (x : Code) := divide (fun a b => decide (a ≤ b)) x.length x

def ordered (L : List Code) : List Code :=
  divide (fun a b => !(b.lex a)) L.length (L.map orderedRow)

theorem in_ordered {L : List Code} {s : Code} (h : s ∈ L) :
    ∃ t ∈ ordered L, s.Perm t := by
  refine ⟨orderedRow s, ?_, (divide_perm _ _ _).symm⟩
  exact (divide_perm _ _ _).symm.subset (List.mem_map.mpr ⟨s,h,rfl⟩)

example : ordered [] = [] := by decide +kernel
example : ordered [[47,31]] = [[31,47]] := by decide +kernel
example : ordered [[2,1], [1], [3,0], [1,2], []] =
    [[], [0,3], [1], [1,2], [1,2]] := by decide +kernel

#print axioms in_ordered
end A18.Audit
