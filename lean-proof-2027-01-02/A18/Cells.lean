import A18.FastCheck
import A18.Pool

namespace A18
open GroupBound

def base (F : Code) := fitsFast fiveFast (common ++ F)
def candidates (F G : Code) := fitsFast (base F) G

theorem mem_candidates {w : Nat} {F G : Code} :
    w ∈ candidates F G ↔ w < 65536 ∧ meet w w = 5 ∧
    (∀ f ∈ common ++ F, ok w f = true) ∧ (∀ g ∈ G, ok w g = true) := by
  simp only [candidates,base,fitsFast_eq,fits,List.mem_filter,fiveFast_iff,
    List.all_eq_true,and_assoc]

theorem candidate_eq (F G : Code) :
    ∀ w ∈ fits (fits five (common ++ F)) G, w ∈ candidates F G := by
  intro w hw
  simp only [fits,five,List.mem_filter,List.mem_range,List.all_eq_true,beq_iff_eq,
    and_assoc] at hw
  exact mem_candidates.mpr hw

def Certified (F G : Code) : Prop :=
  ∃ c : Cert, closed (fits (fits five (common ++ F)) G) c = true

theorem certified_of {F G : Code} {pool : Code} (h : candidates F G = pool)
    {c : Cert} (hc : closed pool c = true) : Certified F G := by
  subst pool
  refine ⟨c,?_⟩
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at hc ⊢
  exact ⟨⟨hc.1.1,fun w hw => hc.1.2 w (candidate_eq _ _ _ hw)⟩,hc.2⟩

theorem Certified.exclude {F G : Code} (h : Certified F G) (S : Code) : ¬ Residual F G S := by
  obtain ⟨c,hc⟩ := h
  exact fun hs => closed_sound _ _ c hc ⟨S,hs⟩

#print axioms certified_of
end A18
