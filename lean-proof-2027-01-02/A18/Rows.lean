import A18.Cells
import A18.Plain
import A18.ClassValid
import A18.Reduction

namespace A18
open GroupBound

def partnerOK (F G : Code) :=
  ClassCheck.familyOK G && G.all (fun g => F.all (fastOK g))

theorem partner_sound {F G : Code} (h : partnerOK F G = true) : Partners F G := by
  simp only [partnerOK,Bool.and_eq_true,List.all_eq_true,fastOK_eq] at h
  exact ⟨ClassCheck.family_sound h.1,h.2⟩

theorem plain_cell {F G pool : Code} {groups : List Code}
    (h : candidates F G = pool) (hc : plain pool groups = true) : Certified F G := by
  obtain ⟨c,he⟩ := plain_sound hc
  exact certified_of h he

theorem weighted_cell {F G pool : Code} {c : Cert}
    (h : candidates F G = pool) (hc : closedFast pool c = true) : Certified F G := by
  rw [closedFast_eq] at hc
  exact certified_of h hc

def Listed (F : Code) (rows : List Code) : Prop :=
  ∀ G, Partners F G → ∃ B ∈ rows, G.Perm B

def Verified (F : Code) (rows : List Code) : Prop :=
  ∀ B ∈ rows, Certified F B

theorem rows_suffice {rows : Code → List Code} (h : ∀ F ∈ classes, Listed F (rows F))
    (v : ∀ F ∈ classes, Verified F (rows F)) : Covered := by
  intro F hf G hg
  obtain ⟨B,hb,he⟩ := h F hf G hg
  exact ⟨B,he,v F hf B hb⟩

theorem missing {F G : Code} {rows : List Code} (h : Partners F G)
    (e : ¬ ∃ B ∈ rows, G.Perm B) : ¬ Listed F rows :=
  fun full => e (full G h)

#print axioms rows_suffice
end A18
