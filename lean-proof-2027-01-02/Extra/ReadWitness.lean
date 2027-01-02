import A18.Witness

/-!
Executable check only. The reader does not establish that its input lists
all possible stars or completions. It checks every proposed coordinate
order and target, the sorted order of the sources, and the reported counts.
-/
open A18 A18.Witness

def main (args : List String) : IO Unit := do
  let [path] := args
    | throw <| IO.userError "usage: lean --run Extra/ReadWitness.lean Extra/Anchors.txt"
  let lines ← IO.FS.lines path
  unless lines.size == 24624 + 8832 do throw <| IO.userError "wrong row count"
  let mut lastStar : Code := []
  let mut lastFamily : Code := []
  let mut stars := Array.replicate 3 0
  let mut completions := Array.replicate 3 0
  let mut hits := Array.replicate 82 0
  for k in [0:lines.size] do
    let some (n :: i :: tail) := (lines[k]!.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"row {k+1} is malformed"
    let F := tail.take n
    let p := tail.drop n
    unless tail.length == n + 16 && decide (F.Pairwise (· < ·)) do
      throw <| IO.userError s!"row {k+1} has wrong size or unsorted blocks"
    if k < 24624 then
      unless n == 4 && decide (lastStar < F) && starOK F p i do
        throw <| IO.userError s!"star witness {k+1} rejected"
      stars := stars.modify i (·+1)
      lastStar := F
    else
      unless n == 15 && decide (lastFamily < F) && anchorOK F p i do
        throw <| IO.userError s!"family witness {k+1} rejected"
      let j := reps.idxOf (link F 0)
      completions := completions.modify j (·+1)
      hits := hits.modify i (·+1)
      lastFamily := F
  unless stars == #[7776,1296,15552] && completions == #[664,6690,1478] &&
    hits.all (· > 0) do throw <| IO.userError "wrong counts or unused class"
  IO.println s!"24624 stars {stars}, 8832 completions {completions}, 82 target classes"
  IO.println "All 33456 relabelling witnesses accepted. Exhaustiveness is a separate obligation."
