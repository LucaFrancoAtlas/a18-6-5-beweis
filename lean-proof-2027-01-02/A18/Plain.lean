import A18.FastMeet
import A18.GroupBound

/-!
For partitions, compare one sorted list against the candidate pool.
Test each unordered pair inside a group once, including the diagonal.
No ordering, uniqueness or weight assumption about the input is needed for soundness.
-/
namespace A18
open GroupBound

private def triangle : List Nat → Bool
  | [] => true
  | a :: xs => !fastOK a a && xs.all (fun b => !fastOK a b) && triangle xs

private theorem triangle_sound {g : List Nat} (h : triangle g = true) : isGroup g = true := by
  simp only [isGroup, List.all_eq_true]
  induction g with
  | nil => simp
  | cons a xs ih =>
    simp only [triangle, Bool.and_eq_true, List.all_eq_true, fastOK_eq] at h
    obtain ⟨⟨haa, ha⟩, ht⟩ := h
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx₁ <;> rcases List.mem_cons.mp hy with rfl | hy₁
    · exact haa
    · exact ha _ hy₁
    · have hswap : ok x y = ok y x := by unfold ok meet; rw [Nat.and_comm x y]
      rw [hswap]
      exact ha _ hx₁
    · exact ih ht _ hx₁ _ hy₁

private def unitGroups (gs : List (List Nat)) : List Group := gs.map fun g => (1, g)

private theorem paid_unit {gs : List (List Nat)} {w : Nat} (hw : w ∈ gs.flatten) :
    1 ≤ paid (unitGroups gs) w := by
  induction gs with
  | nil => simp at hw
  | cons g gs ih =>
    rw [List.flatten_cons, List.mem_append] at hw
    change 1 ≤ paid ((1, g) :: unitGroups gs) w
    rw [paid]
    by_cases h : w ∈ g
    · rw [if_pos h]; omega
    · rw [if_neg h, Nat.zero_add]
      exact ih (hw.resolve_left h)

private theorem cost_unit (gs : List (List Nat)) : cost (unitGroups gs) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change cost ((1, g) :: unitGroups gs) = gs.length + 1
    rw [cost, ih, Nat.add_comm]

-- The input length is fuel for structural recursion.
-- Membership is preserved at every depth, including zero.
private def arrange : Nat → List Nat → List Nat
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | d+1, x :: y :: xs =>
    let parts := (y :: xs).partition (fun z => z < x)
    arrange d parts.1 ++ x :: arrange d parts.2

private theorem mem_arrange {w : Nat} {xs : List Nat} {d : Nat} :
    w ∈ arrange d xs ↔ w ∈ xs := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    match xs with
    | [] => rfl
    | [_] => rfl
    | x :: y :: ys =>
      rw [arrange]
      simp only [List.mem_append, List.mem_cons, ih]
      rw [or_left_comm, ← List.mem_partition, List.mem_cons]

def plain (pool : List Nat) (groups : List (List Nat)) : Bool :=
  decide (groups.length ≤ 34) && groups.all triangle &&
    (arrange pool.length groups.flatten == pool)

theorem plain_sound {pool groups} (h : plain pool groups = true) :
    ∃ c : GroupBound.Cert, GroupBound.closed pool c = true := by
  simp only [plain, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlen, hg⟩, he⟩ := h
  refine ⟨⟨1, unitGroups groups⟩, ?_⟩
  simp only [closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g hmem
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
    exact triangle_sound (hg _ hu)
  · intro w hw
    rw [← he] at hw
    exact paid_unit (mem_arrange.mp hw)
  · rw [cost_unit]; omega

example : plain [] [] = true := by decide +kernel
example : plain [31, 47] [[47, 31]] = true := by decide +kernel
example : plain [31, 227] [[227], [31]] = true := by decide +kernel
example : plain [31, 227] [[31, 227]] = false := by decide +kernel
example : plain [31, 47] [[31]] = false := by decide +kernel
example : plain [1] [[1]] = false := by decide +kernel
example : plain [] (List.replicate 35 []) = false := by decide +kernel

#print axioms plain_sound
end A18
