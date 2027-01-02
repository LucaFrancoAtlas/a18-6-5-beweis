import A18.Rows
import A18.Universes
import A18.Search
import A18.Witness
import A18.MoveZero

/- End-to-end reduction to finite checks. No file reader is part of
the trusted definitions, and the number of cases is never a hypothesis. -/
namespace A18
open GroupBound Witness

def Aligned (S : Code) :=
  ∃ p, Reindex p ∧ p.head? = some 0 ∧ ∃ R ∈ reps, (strip S p).Perm R
def Represented (F : Code) :=
  ∃ p R, Reindex p ∧ R ∈ classes ∧ (strip F p).Perm R

def StarObligation := ∀ S ∈ enumerate 4 stars, Aligned S
def AnchorObligation :=
  ∀ R ∈ reps, ∀ T ∈ enumerate 11 (prolong R), Represented (R ++ T)
def PartnerObligation :=
  ∀ F ∈ classes, ∀ T ∈ enumerate 15 (allowed F), ∃ G, T.Perm G ∧ Certified F G

theorem on_stars (hs : StarObligation) (F : Code) (hf : Family F) (hd : degree F 0 = 4) :
    Aligned (link F 0) := by
  obtain ⟨S,hS,he⟩ := enumerate_complete (S := link F 0) (k := 4) hd
    (hf.2.2.filter _) (link_subset hf)
  obtain ⟨p,hp,hz,R,hR,hr⟩ := hs S hS
  exact ⟨p,hp,hz,R,hR,(he.map _).trans hr⟩

theorem align_zero {S : Code} {p : List Nat} (hz : p.head? = some 0) :
    link (strip S p) 0 = strip (link S 0) p := by
  cases p with
  | nil => contradiction
  | cons i p =>
    simp at hz
    subst i
    simp only [link,strip,List.filter_map,Function.comp_def,Relabel.bit_head]

theorem from_anchors (ha : AnchorObligation) {F : Code} (hf : Family F)
    (hd : degree F 0 = 4) (hs : Aligned (link F 0)) : Represented F := by
  obtain ⟨p,hp,hz,R,hR,hr⟩ := hs
  let L := strip F p
  have hL : Family L := hp.mapFamily hf
  have hl : (link L 0).Perm R := by
    unfold L
    rw [align_zero hz]
    exact hr
  have hl4 : degree L 0 = 4 := by
    unfold degree L
    rw [align_zero hz,strip,List.length_map]
    exact hd
  have ht : (rest L 0).length = 11 := by
    have := rest_length L 0
    rw [hl4,hL.1] at this
    omega
  have sub : rest L 0 ⊆ prolong R := by
    intro w hw
    obtain ⟨hb,h0,hall⟩ := mem_prolong.mp (rest_subset hL hw)
    exact mem_prolong.mpr ⟨hb,h0,fun _ ha => hall _ (hl.symm.subset ha)⟩
  obtain ⟨T,ht',he⟩ := enumerate_complete ht (hL.2.2.filter _) sub
  obtain ⟨q,M,hq,hm,hh⟩ := ha R hR T ht'
  have hu : (link L 0 ++ rest L 0).Perm L := List.filter_append_perm _ _
  have hv : L.Perm (R ++ T) := hu.symm.trans (hl.append he)
  obtain ⟨r,hri,hco⟩ := composeReindex hp hq
  refine ⟨r,M,hri,hm,?_⟩
  rw [← hco]
  exact (hv.map _).trans hh

theorem classify_of (hs : StarObligation) (ha : AnchorObligation) : Classification :=
  classification_at_zero fun F hf hd => from_anchors ha hf hd (on_stars hs F hf hd)

theorem covered_of (h : PartnerObligation) : Covered := by
  intro F hf G hg
  obtain ⟨T,ht,he⟩ := enumerate_complete hg.1.1 hg.1.2.2 (partners_subset hg)
  obtain ⟨B,hb,hc⟩ := h F hf T ht
  exact ⟨B, he.trans hb,hc⟩

theorem maximum_from_search (hs : StarObligation) (ha : AnchorObligation)
    (hg : PartnerObligation) : Maximum 69 :=
  maximum_of (classify_of hs ha) (covered_of hg)

#check maximum_from_search
#print axioms maximum_from_search
end A18
