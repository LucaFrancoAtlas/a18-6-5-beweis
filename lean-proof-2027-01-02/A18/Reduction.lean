import A18.Incidence
import A18.Normalize
import A18.Transport
import A18.Saturation
import A18.Binary
import A18.GroupBound

namespace A18
open GroupBound

/-- A representative of the first link and the *entire* second link are
required.  Either order of the 15 second-link blocks may be used. -/
def Covered : Prop :=
  ∀ R ∈ classes, ∀ G, Partners R G →
    ∃ B, G.Perm B ∧ ∃ c : Cert, closed (fits (fits five (common ++ R)) B) c = true

theorem no_extension (hc : Classification) {F : Code} (h : Family F)
    {w : Nat} (hw : Block w) (hf : ∀ f ∈ F, meet w f ≤ 1) : False := by
  obtain ⟨p,R,hp,hr,he⟩ := hc F h
  obtain ⟨hlt,hm,ht⟩ := hp.mapBlock hw
  refine saturated hr _ hlt hm ht ?_
  intro f hfr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (he.symm.subset hfr)
  rw [hp.iso hw.1]
  exact hf a ha

theorem packing_size (hc : Classification) {F : Code} (h : Packing F) : F.length ≤ 15 := by
  cases F with
  | nil => simp
  | cons w T =>
    by_cases hlt : T.length < 15
    · simp; omega
    obtain ⟨h0,h1⟩ := List.pairwise_cons.mp h.2
    have H : Family (T.take 15) := by
      refine ⟨by rw [List.length_take]; omega, ?_, h1.sublist (List.take_sublist _ _)⟩
      exact fun _ ha => h.1 _ (List.mem_cons_of_mem _ ((List.take_sublist _ T).subset ha))
    exact (no_extension hc H (h.1 _ List.mem_cons_self)
      (fun a ha => h0 a ((List.take_sublist _ T).subset ha))).elim

theorem degree_le20 (hc : Classification) {C : Code} (h : Valid C) :
    ∀ x ∈ points, degree C x ≤ 20 := by
  intro x hx
  by_cases hd : 20 ≤ degree C x
  · obtain ⟨y,hy,hxy,he⟩ := exists_co5 h (co_le5 h) hx hd
    obtain ⟨p,hl,hp,ht⟩ := normalize h hx hy hxy he
    have hf : Frame C x y p := ⟨hl,hp,ht⟩
    have h15 := packing_size hc (side_packing h hf)
    rw [strip,List.length_map] at h15
    have hsum := rest_length (link C x) y
    change _ + co C x y = degree C x at hsum
    omega
  · omega

/-- Complete combinatorial reduction before the first symmetry quotient. -/
theorem reduce70 {C : Code} (h : Valid C) (hl : C.length = 70)
    (hd : ∀ x ∈ points, degree C x ≤ 20) :
    ∃ F G S, Family F ∧ Partners F G ∧ Residual F G S := by
  obtain ⟨x,hx,y,hy,hxy,_,_,he,ha,hb,hs⟩ := split70 h hl hd (co_le5 h)
  obtain ⟨p,hlen,hp,ht⟩ := normalize h hx hy hxy he
  exact project_all h (x := x) (y := y) (p := p) ⟨hlen,hp,ht⟩ ha hb hs

theorem no70_of (hc : Classification) (he : Covered) {C : Code} (h : Valid C)
    (hl : C.length = 70) : False := by
  obtain ⟨F,G,S,hf,hg,hs⟩ := reduce70 h hl (degree_le20 hc h)
  obtain ⟨p,R,hp,hr,hh⟩ := hc F hf
  obtain ⟨hg',hs'⟩ := transport hp hh hg hs
  obtain ⟨B,hB,c,hc'⟩ := he R hr _ hg'
  apply closed_sound _ _ c hc'
  refine ⟨strip S p,hs'.1,hs'.2.1,?_⟩
  intro s hm
  obtain ⟨hw,hd,hf',hg''⟩ := hs'.2.2 s hm
  exact ⟨hw,hd,hf',fun b hb => hg'' b (hB.symm.subset hb)⟩

theorem upper_of (hc : Classification) (he : Covered) (C : Code) (h : Valid C) :
    C.length ≤ 69 := by
  by_cases hl : 70 ≤ C.length
  · have hh : Valid (C.take 70) :=
      ⟨fun _ hw => h.1 _ ((List.take_sublist _ C).subset hw),
        h.2.sublist (List.take_sublist _ C)⟩
    exact (no70_of hc he hh (by rw [List.length_take]; omega)).elim
  · omega

/-- A maximum has an attaining code and bounds every binary code. -/
def Maximum (m : Nat) : Prop :=
  (∃ B : List BinaryWord, BinaryCode B ∧ B.length = m) ∧
  ∀ B : List BinaryWord, BinaryCode B → B.length ≤ m

theorem not_maximum_68 : ¬ Maximum 68 := by
  intro h
  obtain ⟨B,hb,hl⟩ := binary_lower
  have hh := h.2 B hb
  omega

/-- Conditional only. Neither enumeration hypothesis is a Lean axiom. -/
theorem maximum_of (hc : Classification) (he : Covered) : Maximum 69 := by
  refine ⟨binary_lower, ?_⟩
  intro B hB
  have hu := upper_of hc he _ ((valid_map_iff B).mpr hB)
  rwa [List.length_map] at hu

#check maximum_of
#print axioms degree_le20
#print axioms reduce70
#print axioms not_maximum_68
#print axioms maximum_of
end A18
