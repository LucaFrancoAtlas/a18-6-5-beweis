import ACSound

/-! A one-row fixture on the first real star. The bit field stores the
positive branch followed by a 16-bit index. The negative branch has
zero rows and is closed by the empty cover. -/
namespace AC.Controls
open A18

def star : Code := [585,1169,4385,43009]
def table (n : Nat) : Code := if n = 9 then [585,2186,1169,4385,43009] else []
def mat : Nat := 2^256 + 2^(256*3) + 2^(256*7) + 2^(256*11)
def fixture (idx : Nat) : Nat := 0xb731 + 16 * 65536 + idx * 2^40

example : 2186 ∈ prolong star := by
  rw [mem_prolong]
  unfold Block
  decide +kernel

example : check 0 1 0 0 9 [1,2] (fun i => if i = 9 then [2,1] else []) = true := by
  decide +kernel
example : check 0 1 0 0 8 [1,2] (fun i => if i = 9 then [2,1] else []) = false := by
  decide +kernel

theorem packed : Covered mat table 1 1 star :=
  .eval 2 (fixture 9) (by decide +kernel)

theorem split : Covered mat table 1 1 star :=
  .branch 1 3 7 11 (by decide) (.eval 1 9 (by decide +kernel)) (.eval 1 0 (by decide +kernel))

theorem recovered : ∃ i : Nat, (star ++ [2186]).Perm (table i) := by
  apply covered_sound (V := [2186]) packed
  · decide +kernel
  · unfold Block; decide +kernel
  · exact fun _ h => h
  · simp
  · rfl

-- Remove the only accepted row, give a wrong index, corrupt its mask,
-- or reduce the fuel. All four must be rejected.
example : check mat 2 1 1 (fixture 9) star (fun _ => []) = false := by decide +kernel
example : check mat 2 1 1 (fixture 8) star table = false := by decide +kernel
example : check mat 2 1 1 (fixture 9) star (fun _ => 2187 :: star) = false := by decide +kernel
example : check mat 1 1 1 (fixture 9) star table = false := by decide +kernel

#print axioms recovered
end AC.Controls
