import PCBridge
import A18.Pilot02

/-!
One real member of the first partner in class 02 is selected at a
positive split. That member starts at coordinate zero. Its lookup index
is 41075, which needs the upper bits of an unsigned 16-bit index.
The large matrix test below checks only the encoding of the domain.
-/
namespace PC.Controls
open A18

def saved := Pilot02.G0.erase 1297
def table (n : Nat) : Code := if n = 41075 then Pilot02.G0 else []
def mat : Nat := 1 + 2^(320*4) + 2^(320*8) + 2^(320*10)
def fixture (idx : Nat) : Nat := 0xa840 + 16 * 65536 + idx * 2^40

example : 1297 ∈ Pilot02.G0 := by decide +kernel
example : quad 0 4 8 10 = 1297 := by decide +kernel
example : check 0 1 0 0 0 [1,2] (fun i => if i = 0 then [2,1] else []) = true := by
  decide +kernel
example : check 0 1 0 0 65535 [1,2] (fun i => if i = 65535 then [2,1] else []) = true := by
  decide +kernel
example : check 0 1 0 0 65534 [1,2] (fun i => if i = 65535 then [2,1] else []) = false := by
  decide +kernel

theorem packed : Covered mat table 1 1 saved :=
  .eval 2 (fixture 41075) (by decide +kernel)

theorem split : Covered mat table 1 1 saved :=
  .branch 0 4 8 10 (by decide) (.eval 1 41075 (by decide +kernel)) (.eval 1 0 (by decide +kernel))

theorem recovered : ∃ i : Nat, (saved ++ [1297]).Perm (table i) := by
  apply covered_sound (V := [1297]) packed
  · decide +kernel
  · unfold Block; decide +kernel
  · exact fun _ h => h
  · simp
  · rfl

-- Missing result, truncated index, corrupted block, inadequate fuel.
example : check mat 2 1 1 (fixture 41075) saved (fun _ => []) = false := by decide +kernel
example : check mat 2 1 1 (fixture (41075%16384)) saved table = false := by decide +kernel
example : check mat 2 1 1 (fixture 41075) saved (fun _ => 1296::saved) = false := by decide +kernel
example : check mat 1 1 1 (fixture 41075) saved table = false := by decide +kernel

#print axioms recovered
-- All 276 admissible single blocks, in increasing order.
def C02 : Nat := 0xfffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000ffffffc0000000000000000000000003ffffffffffe00000000000000000000000000000000000000000003ffffff000000000000000000000000000001fffffffffff000000000000000000000000000000000000000ffffffc0000000000000000000000000000000000fffffffffff800000000000000f000003c00000f800003ff0000000003ff000000001ff800000000fffc00000007c000000000000000000003e000007e000000fff000000000fff000000007fc0000000003ffe000003e0000000000000f80000000000001f80000000fff000000000ff800000003ffc0000000001fff0001f00000000000007800021e000041060000e00e00f00380e00007801c0603c03e00e003001c00c6218000000000000000002001f0080081c3800001c00fc070000e007e0301e03801e01800f00300211c40000000000008078011000f00000000701c0030003c001c018001e0e01807001f07800e00e018c2300000000000044070081108842041220c9308288c3000830066601210020421181060890090151320000000000080040e008884421024114240c11663084c00c00019800500229884841200804c82a8500000000000422201c444423108128c2108348110c60310381986688895104663420c4472036844800000000000201149000000008400581a2220005a250842255150445244001592011020412a0a10e00000000000110824802220a000000085018205a180a209808c0d2000288160492848118805a44a100000000000008092400011500208240004504a045815245222a2812800488a2400a502241051a50
def U02 : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem class02_good : good C02 U02 (allowed Pilot02.F) = true := by decide +kernel

#print axioms class02_good

/-- Actual deletion control. Removing the first of the nine partners of
class 02 makes any complete proof tree for that reduced table impossible. -/
theorem removed_G0 :
    ¬ Covered C02 (lookup Pilot02.rows.tail Pilot02.G1) 15 U02 [] :=
  fun hc => Pilot02.removed_row (listed_of_root class02_good hc (by decide +kernel))

#print axioms removed_G0
end PC.Controls
