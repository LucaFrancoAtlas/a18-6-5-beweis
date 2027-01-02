import A18.GroupBound
import A18.FastMeet
import A18.Model

namespace A18
open GroupBound

def fitsFast (base fixed : Code) :=
  base.filter fun w => fixed.all fun f => fastOK w f

def closedFast (pool : Code) (c : Cert) : Bool :=
  c.groups.all (fun g => g.2.all fun a => g.2.all fun b => !fastOK a b) &&
  pool.all (fun w => c.unit ≤ paid c.groups w) &&
  decide (cost c.groups < 35 * c.unit)

theorem fitsFast_eq (base fixed : Code) : fitsFast base fixed = fits base fixed := by
  simp only [fitsFast,fits,fastOK_eq]

theorem closedFast_eq (pool : Code) (c : Cert) : closedFast pool c = closed pool c := by
  simp only [closedFast,closed,isGroup,fastOK_eq]

example : closedFast [31,47] ⟨1,[(1,[31,47])]⟩ = true := by decide +kernel
example : closedFast [31,47] ⟨1,[(1,[31])]⟩ = false := by decide +kernel
example : closedFast [31,227] ⟨1,[(1,[31,227])]⟩ = false := by decide +kernel

theorem solve_pool {F G pool : Code} {c : Cert}
    (cover : ∀ s, s < 65536 → meet s s = 5 → (∀ f ∈ common ++ F, ok s f = true) →
      (∀ g ∈ G, ok s g = true) → s ∈ pool)
    (hc : closedFast pool c = true) :
    ∀ S, ¬ Residual F G S := by
  intro S hs
  rw [closedFast_eq] at hc
  suffices hh : closed (fits (fits five (common ++ F)) G) c = true from
    closed_sound _ _ c hh ⟨S,hs⟩
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at hc ⊢
  refine ⟨⟨hc.1.1,?_⟩,hc.2⟩
  intro s hm
  simp only [fits, five,List.mem_filter,List.mem_range,List.all_eq_true,beq_iff_eq] at hm
  exact hc.1.2 s (cover s hm.1.1.1 hm.1.1.2 hm.1.2 hm.2)

#print axioms solve_pool
end A18
