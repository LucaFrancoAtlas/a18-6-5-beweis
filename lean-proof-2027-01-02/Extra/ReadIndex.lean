import A18.IndexData
open A18 A18.CheckedIndex

/- Compare the sources of the 92 checked chunks with the decoded
anchored families used for the independent executable enumeration. -/
def main : IO Unit := do
  let data ← IO.FS.lines "Extra/Anchors.txt"
  let mut fs : Array Code := #[]
  for l in data do
    let some (n::_::tail) := (l.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad map")
    if n == 15 then fs := fs.push (tail.take 15)
  unless fs.toList == index do throw (IO.userError "different input families")
  IO.println s!"{fs.size} identical input families"
