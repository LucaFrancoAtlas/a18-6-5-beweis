import A18.CheckAll

/- This executable reads untrusted data. All checks have soundness
lemmas in A18.CheckAll. Its terminal output is not a kernel theorem. -/
open A18 A18.Audit GroupBound
namespace GroupBound
def u (d : ByteArray) (i n : Nat) : Nat :=
  (List.range n).foldr (fun k a => a * 256 + (d.get! (i + k)).toNat) 0

def readWeighted (d : ByteArray) (pool : Array Nat) (m i : Nat) (acc : List Group) :
    List Group × Nat :=
  match m with
  | 0 => (acc,i)
  | k+1 =>
    let size := u d (i + 4) 1
    let g := (List.range size).map fun k => pool[u d (i + 5 + 2 * k) 2]!
    readWeighted d pool k (i + 5 + 2 * size) ((u d i 4, g) :: acc)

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

def parseMaps (file : String) : IO (List WitnessRow × List WitnessRow) := do
  let lines ← IO.FS.lines file
  let mut S : Array WitnessRow := #[]
  let mut F : Array WitnessRow := #[]
  for line in lines do
    let some (n::i::tail) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad map")
    unless tail.length == n + 16 do throw (IO.userError "bad width")
    let w : WitnessRow := ⟨tail.take n, tail.drop n, i⟩
    if n == 4 then S := S.push w
    else if n == 15 then F := F.push w
    else throw (IO.userError "unknown map type")
  return (S.toList,F.toList)

def readBatch (n : Nat) (dir : String) (data : Bool) : IO Batch := do
  let some f := classes[n]? | throw (IO.userError "bad class")
  let id := if n < 10 then s!"0{n}" else s!"{n}"
  let l ← IO.FS.readBinFile s!"{dir}/links/{id}.links"
  unless l.size > 0 && l.size % 30 == 0 do throw (IO.userError "bad links")
  let c ← if data then IO.FS.readBinFile s!"{dir}/work/cert/{id}.bin" else pure ByteArray.empty
  let mut i := 0
  let mut rows : Array (Code × Evidence) := #[]
  let initial := base f
  for k in [0:l.size/30] do
    let g := (List.range 15).map fun j => u l (30*k+2*j) 2
    if data then
      let pool := fitsFast initial g
      if i >= c.size then throw (IO.userError "missing certificate")
      let (cert, j) := readCert c pool.toArray i
      let e : Evidence := if u c i 1 == 255 then .weighted cert else .partition (cert.groups.map Prod.snd)
      rows := rows.push (g,e)
      i := j
    else rows := rows.push (g,.partition [])
  unless i == c.size do throw (IO.userError "unused bytes")
  return ⟨f,rows.toList⟩

def main (args : List String) : IO Unit := do
  match args with
  | ["maps"] =>
    let (s,a) ← parseMaps "Extra/Anchors.txt"
    unless starsOK s do throw (IO.userError "starsOK failed")
    unless anchorsOK a do throw (IO.userError "anchorsOK failed")
    IO.println s!"starsOK {s.length} anchorsOK {a.length}"
  | [mode,num] =>
    let n := num.toNat!
    let b ← readBatch n "." (mode == "fast" || mode == "both")
    let success := match mode with
      | "fast" => validated b
      | "search" => exhaustive b
      | "both" => checkBatch b
      | "drop" => exhaustive {b with rows := b.rows.tail}
      | _ => false
    unless success do throw (IO.userError s!"{mode} rejected for class {n}")
    IO.println s!"{mode} {n} {b.rows.length} accepted"
  | _ => throw (IO.userError "maps | fast N | search N | both N | drop N")
