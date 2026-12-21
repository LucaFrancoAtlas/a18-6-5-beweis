import Lean
theorem saturation (m s : Nat) (h : 5*m <= 20*s + 19*(18-s)) (hs : s <= 18) :
    (m = 72 -> s = 18) /\ (m = 71 -> 13 <= s) /\ (m = 70 -> 8 <= s) := by
  omega
theorem coveredPartner (s c : Nat) (hs : 8 <= s) (hc : 11 <= c) :
    17 < (s-1) + c := by
  omega
#print axioms saturation
#print axioms coveredPartner
