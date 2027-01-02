import A18.Result
import A18.StarUnique

/-!
Independent reduction of the point bound to the three star representatives.
It does not use exhaustiveness of the 82 classes or any partner certificates.
The executable at the end evaluates the three finite searches. Its output
does not discharge the Boolean hypothesis of the theorems below.
-/
namespace A18.Degree
open GroupBound Witness

-- A toy check and its opposite: fixing one fewer block allows solutions.
example : (enumerate 3 [7,11,28]).isEmpty = true := by decide +kernel
example : (enumerate 2 [7,11,28]).isEmpty = false := by decide +kernel

def checkStar (R : Code) := (enumerate 12 (prolong R)).isEmpty

def checkThree : Bool := reps.all checkStar

theorem map_packing {p : List Nat} (hp : Reindex p)
    {F : Code} (h : Packing F) : Packing (strip F p) := by
  constructor
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact hp.mapBlock (h.1 _ ha)
  · apply List.pairwise_map.mpr
    apply h.2.imp_of_mem
    intro a b ha _ hab
    rwa [hp.iso (h.1 a ha).1]

theorem sixteen_star {F : Code} (h : Packing F) (hl : F.length = 16) :
    ∃ R ∈ reps, ∃ T : Code, T.length = 12 ∧ Packing T ∧ T ⊆ prolong R := by
  have hm := marked_bound h
  rw [hl] at hm
  obtain ⟨x,hx,h4⟩ := List.countP_pos_iff.mp
    (show 0 < (List.range 15).countP (fun y => degree F y == 4) by omega)
  let p := x :: Relabel.spinTail x
  have hp : Reindex p := Relabel.spin x hx
  let L := strip F p
  have hL : Packing L := map_packing hp h
  have hlL : L.length = 16 := (List.length_map _).trans hl
  have hd : degree L 0 = 4 := (Relabel.degree_head _ _ _).trans (beq_iff_eq.mp h4)
  have hS : Packing (link L 0) :=
    ⟨fun _ hw => hL.1 _ (List.mem_filter.mp hw).1,hL.2.filter _⟩
  obtain ⟨R,hR,⟨q,hq,hz,hr⟩,_⟩ := StarTypes.star_unique hS hd
    (fun _ hw => (List.mem_filter.mp hw).2)
  let M := strip L q
  have hM : Packing M := map_packing hq hL
  have hmr : (link M 0).Perm R := by
    unfold M
    rw [align_zero hz]
    exact hr
  have hdm : degree M 0 = 4 := by
    unfold degree M
    rw [align_zero hz,strip,List.length_map]
    exact hd
  have hml : M.length = 16 := (List.length_map _).trans hlL
  have hs := rest_length M 0
  have ht : Packing (rest M 0) :=
    ⟨fun _ hw => hM.1 _ (List.mem_filter.mp hw).1,hM.2.filter _⟩
  refine ⟨R,hR,rest M 0,by omega,ht,?_⟩
  have hv : (link M 0 ++ rest M 0).Perm M := List.filter_append_perm _ _
  have hx := (List.pairwise_append.mp (hv.symm.pairwise hM.2 Search.flip)).2.2
  intro w hw
  refine mem_prolong.mpr ⟨ht.1 w hw, by simpa using (List.mem_filter.mp hw).2,?_⟩
  exact fun _ ha => Search.flip (hx _ (hmr.symm.subset ha) _ hw)

theorem no_sixteen (hb : checkThree = true) {F : Code} (h : Packing F)
    (hl : F.length = 16) : False := by
  obtain ⟨R,hR,T,ht,hp,hs⟩ := sixteen_star h hl
  obtain ⟨U,hu,_⟩ := enumerate_complete ht hp.2 hs
  have he : (enumerate 12 (prolong R)).isEmpty = true := List.all_eq_true.mp hb R hR
  rw [List.isEmpty_iff.mp he] at hu
  exact List.not_mem_nil hu

theorem packing_size (hb : checkThree = true) {F : Code} (h : Packing F) :
    F.length ≤ 15 := by
  by_cases he : F.length ≤ 15
  · exact he
  have ha := List.take_sublist 16 F
  have ht : Packing (F.take 16) :=
    ⟨fun _ hw => h.1 _ (ha.subset hw),h.2.sublist ha⟩
  exact (no_sixteen hb ht (by rw [List.length_take]; omega)).elim

theorem degree_le20 (hb : checkThree = true) {C : Code} (h : Valid C) :
    ∀ x ∈ points, degree C x ≤ 20 := by
  intro x hx
  by_cases hd : 20 ≤ degree C x
  · obtain ⟨y,hy,hxy,he⟩ := exists_co5 h (co_le5 h) hx hd
    obtain ⟨p,hl,hp,ht⟩ := normalize h hx hy hxy he
    have hf : Frame C x y p := ⟨hl,hp,ht⟩
    have h15 := packing_size hb (side_packing h hf)
    rw [strip,List.length_map] at h15
    have hsum := rest_length (link C x) y
    change _ + co C x y = degree C x at hsum
    omega
  · omega

#check degree_le20
#print axioms sixteen_star
#print axioms degree_le20
end A18.Degree

open A18 A18.Witness

def main : IO Unit := do
  for s in reps do
    let pp := prolong s
    let rs := enumerate 12 pp
    IO.println s!"Star {s}, {pp.length} candidate blocks, {rs.length} completions with twelve blocks"
    unless rs.isEmpty do throw <| IO.userError "A completion was found"
  IO.println "All three searches returned empty lists. Executable evaluation only."
