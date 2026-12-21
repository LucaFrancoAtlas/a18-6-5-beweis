import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide

-- Strict parser for the one-clause-per-line DIMACS files made by this project.
def readProjectCNF (path : System.FilePath) : IO (CNF Nat) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let lines := lines.map (fun s => s.trim) |>.filter (fun s => s != "")
  let header :: rows := lines | throw (IO.userError "missing header")
  let ["p", "cnf", ns, ms] := header.splitOn " " | throw (IO.userError "bad header")
  let some n := ns.toNat? | throw (IO.userError "bad n")
  let some m := ms.toNat? | throw (IO.userError "bad m")
  if rows.length != m then throw (IO.userError "clause count mismatch")
  let mut result : Array (CNF.Clause Nat) := #[]
  for row in rows do
    let tokens := row.splitOn " "
    let mut clause : Array (Nat × Bool) := #[]
    for token in tokens.dropLast do
      let some i := token.toInt? | throw (IO.userError "invalid literal")
      if i == 0 || i.natAbs > n then throw (IO.userError "literal out of range")
      clause := clause.push (i.natAbs - 1, i > 0)
    if tokens.getLast? != some "0" then throw (IO.userError "clause not terminated")
    result := result.push clause.toList
  return result.toList

def main (args : List String) : IO UInt32 := do
  let [cnf, cert] := args | throw (IO.userError "usage: lean --run CheckLRAT.lean CNF LRAT")
  let formula ← readProjectCNF cnf
  let proof ← LRAT.loadLRATProof cert
  if LRAT.check proof formula then
    IO.println "LEAN_LRAT_VERIFIED"
    return 0
  else
    IO.println "LEAN_LRAT_REJECTED"
    return 1

#print axioms Std.Tactic.BVDecide.LRAT.check_sound
