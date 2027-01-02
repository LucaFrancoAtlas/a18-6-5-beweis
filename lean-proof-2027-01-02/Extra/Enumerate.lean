import A18.Search
import A18.Universes
open A18

def naturalOrder (L : List Code) : List Code :=
  (L.map (fun x => x.mergeSort)).mergeSort (fun a b => decide (a ≤ b))

def u16 (d : ByteArray) (i : Nat) : Nat :=
  (d.get! i).toNat + 256 * (d.get! (i+1)).toNat

def fromFile (file : String) : IO (List Code) := do
  let d ← IO.FS.readBinFile file
  unless d.size % 30 == 0 do throw (IO.userError "incomplete row")
  return (List.range (d.size / 30)).map fun i =>
    (List.range 15).map fun j => u16 d (i*30+j*2)

def requireEqual (tag : String) (actual expected : List Code) : IO Unit := do
  let sorted := naturalOrder actual
  unless sorted == expected do
    throw (IO.userError s!"{tag} mismatch, computed {sorted.length}, supplied {expected.length}")
  IO.println s!"{tag} {sorted.length} exact match"

def main (args : List String) : IO Unit := do
  let [kind, val] := args | throw (IO.userError "anchors FILE | partners ID")
  if kind == "anchors" then
    let reps : List Code := [[585,1169,4385,43009],[585,4241,9249,18689],[585,4241,9249,35073]]
    let src := (← IO.FS.lines val).toList.map fun line =>
      let row := (line.splitOn " ").map String.toNat!
      (row.drop 2).take row.head!
    requireEqual "stars" (enumerate 4 stars) (src.take 24624)
    let families := reps.flatMap fun r => (enumerate 11 (prolong r)).map (r ++ ·)
    requireEqual "anchors" families (src.drop 24624)
  else
    let n := val.toNat!
    let lines ← IO.FS.lines "classes.txt"
    let F := (lines[n]!.splitOn " ").filterMap (fun x => x.toNat?)
    unless n < 82 && F.length == 15 do throw (IO.userError "bad index")
    let id := if n < 10 then s!"0{n}" else s!"{n}"
    let expected ← fromFile s!"links/{id}.links"
    requireEqual s!"partners {id}" (enumerate 15 (allowed F)) expected
