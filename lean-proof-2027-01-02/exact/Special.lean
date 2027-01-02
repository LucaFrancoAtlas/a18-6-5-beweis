import Glue

/-! Single records settled by an individual weighted certificate. -/
namespace Packed
open A18 GroupBound Lanes

/-- `m` contains the 15 blocks `B`. -/
def holdsAll (T : Tables) (m : Nat) (B : List Nat) : Bool :=
  decide (B.length = 15) && decide (B.Nodup) &&
  B.all (fun g => T.GT.any (fun r => Nat.beq r.g g && m.testBit r.i))

theorem special_sound {F : Code} {T : Tables} {m : Nat} {B : Code}
    (h : holdsAll T m B = true) (hc : Certified F B) : Closed F T m := by
  intro G S hG hS hm
  simp only [holdsAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Nat.beq_eq] at h
  obtain ⟨⟨hl,hn⟩,ha⟩ := h
  have hsub : B ⊆ G := by
    intro g hg
    obtain ⟨r,hr,he,hb⟩ := ha g hg
    exact he ▸ hm.inn r hr hb
  refine hc.exclude S ⟨hS.1,hS.2.1,?_⟩
  intro s hs
  obtain ⟨h1,h2,h3,h4⟩ := hS.2.2 s hs
  exact ⟨h1,h2,h3,fun g hg => h4 g (hsub hg)⟩
end Packed
