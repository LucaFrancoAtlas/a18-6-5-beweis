import A18.FastCheck
import A18.Pool
import A18.Plain
import A18.ClassValid
open A18
namespace GroupBound
def u (d : ByteArray) (i n : Nat) : Nat :=
  (List.range n).foldr (fun k a => a * 256 + (d.get! (i + k)).toNat) 0

partial def readWeighted (d : ByteArray) (pool : Array Nat) (m i : Nat) (acc : List Group) :
    List Group × Nat :=
  if m == 0 then (acc, i) else
    let size := u d (i + 4) 1
    let g := (List.range size).map fun k => pool[u d (i + 5 + 2 * k) 2]!
    readWeighted d pool (m - 1) (i + 5 + 2 * size) ((u d i 4, g) :: acc)

def readCert (d : ByteArray) (pool : Array Nat) (i : Nat) : Cert × Nat := Id.run do
  if u d i 1 != 255 then
    let mut a : Array (List Nat) := Array.replicate 256 []
    for k in [0:pool.size] do
      a := a.modify (u d (i + k) 1) (pool[k]! :: ·)
    return (⟨1, (a.toList.filter (· != [])).map fun g => (1, g)⟩, i + pool.size)
  let (gs, j) := readWeighted d pool (u d (i + 1) 2) (i + 3) []
  let least := pool.foldl (fun a w => min a (paid gs w)) (cost gs)
  return (⟨least, gs⟩, j)

end GroupBound

open GroupBound

/-- 15 four-element blocks on 0..15, pairwise sharing at most one point, at most one with every triple. -/
def isFamily := ClassCheck.familyOK

def runClass (line certs links : String) : IO Nat := do
  let common := A18.common
  let tokens := (line.splitOn " ").filter (· != "")
  let f := tokens.filterMap fun x => x.trimAscii.toString.toNat?
  unless f.length == tokens.length && isFamily f do throw <| IO.userError "bad class line"
  let base := fitsFast fiveFast (common ++ f)
  let c ← IO.FS.readBinFile certs
  let l ← IO.FS.readBinFile links
  unless l.size > 0 && l.size % 30 == 0 do throw <| IO.userError "bad link file"
  let mut i := 0
  let mut last : List Nat := []
  for n in [0:l.size / 30] do
    let b := (List.range 15).map fun k => u l (30 * n + 2 * k) 2
    unless isFamily b && b.all (fun x => f.all fun y => fastOK x y) && decide (last < b) do
      throw <| IO.userError s!"bad or unordered link {n}"
    last := b
    let pool := fitsFast base b
    let (cert, j) := readCert c pool.toArray i
    let accepted := if u c i 1 == 255 then closedFast pool cert else plain pool (cert.groups.map Prod.snd)
    unless accepted do throw <| IO.userError s!"REJECTED link {n}"
    i := j
  unless i == c.size do throw <| IO.userError "certificate length"
  return l.size / 30

/-- Runs classes START, START+STEP, ... and prints the number of accepted cases. -/
def main (args : List String) : IO Unit := do
  let [classes, certs, links, start, step] := args
    | throw <| IO.userError "usage: groupbound classes.txt CERT_DIR LINK_DIR START STEP"
  let some first := start.toNat? | throw <| IO.userError "START"
  let some width := step.toNat? | throw <| IO.userError "STEP"
  let lines := (← IO.FS.lines classes)
  unless lines.size == 82 && first < 82 && width > 0 do throw <| IO.userError "need 82 classes, START < 82, STEP > 0"
  let mut k := first
  let mut sum := 0
  while k < lines.size do
    let id := if k < 10 then s!"0{k}" else s!"{k}"
    let n ← runClass lines[k]! s!"{certs}/{id}.bin" s!"{links}/{id}.links"
    IO.println s!"class {k}: {n} cases accepted by the verified check"
    sum := sum + n
    k := k + width
  IO.println s!"ACCEPTED {sum}"
