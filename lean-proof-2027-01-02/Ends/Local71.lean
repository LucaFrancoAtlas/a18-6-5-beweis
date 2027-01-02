import A18.MoveZero
import A18.Reduction

/-! No uncovered triple can have two full pairs through the same full
centre. The first 15 coordinates already have a packing bound of four.
For the remaining coordinate, we check the 82 representatives. -/
namespace A18
namespace Upper71
open Relabel

-- A small projection that moves the relevant bit away from coordinate 0.
example : degree (strip [5,6,9] [1,2,0]) 1 = degree [5,6,9] 2 := by decide +kernel

/-- Each named original coordinate survives at some index of the projection. -/
theorem projection_degree (S : Code) {p : List Nat} {z : Nat} (hz : z ∈ p) :
    ∃ i < p.length, degree (strip S p) i = degree S z := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz
  have he' : idx p i = z := by simp [idx,List.getElem?_eq_getElem hi,he]
  refine ⟨i,hi,?_⟩
  simp only [degree,link,strip,List.filter_map,Function.comp_def,bit_idx _ hi,he',List.length_map]

set_option maxHeartbeats 3000000 in
theorem last_coordinate : ∀ F ∈ classes, degree F 15 ≤ 4 := by decide +kernel

/-- The extra check for coordinate 15 upgrades the four-block bound
to all sixteen points, even when the point names are changed. -/
theorem all_coordinates (hc : Classification) {F : Code} (hF : Family F)
    {i : Nat} (hi : i < 16) : degree F i ≤ 4 := by
  obtain ⟨p,R,hp,hR,he⟩ := hc F hF
  have hm := hp.1.symm.subset (List.mem_range.mpr hi)
  obtain ⟨j,hj,hj'⟩ := projection_degree F hm
  rw [hp.len] at hj
  rw [← hj']
  by_cases hj15 : j < 15
  · exact packing_le4 (hp.mapFamily hF).2 (List.mem_range.mpr hj15)
  · have eq : j = 15 := by omega
    rw [eq]
    have hdeg : degree (strip F p) 15 = degree R 15 :=
      by unfold degree link; exact (List.Perm.filter (fun w : Nat => Nat.testBit w 15) he).length_eq
    rw [hdeg]
    exact last_coordinate R hR

end Upper71

/-- If all twenty slots at x are used and xy is a full pair, then every
z outside the five xy words occurs at most four times with x. -/
theorem local71 (hc : Classification) {C : Code} (h : Valid C) {x y z : Nat}
    (hx : x ∈ points) (hy : y ∈ points) (hz : z ∈ points)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hd : degree C x = 20) (hf : co C x y = 5)
    (hh : degree (link (link C x) y) z = 0) : co C x z ≤ 4 := by
  obtain ⟨p,hlen,hp,ht⟩ := normalize h hx hy hxy hf
  have hn : Frame C x y p := ⟨hlen,hp,ht⟩
  have hzp : z ∈ p := by
    have hm := hp.symm.subset hz
    simp only [List.mem_cons] at hm
    exact (hm.resolve_left (Ne.symm hxz)).resolve_left (Ne.symm hyz)
  let S := rest (link C x) y
  have hs : S.length = 15 := by
    have he := rest_length (link C x) y
    change S.length + co C x y = degree C x at he
    omega
  have hF : Family (strip S p) := ⟨by simpa [strip] using hs,side_packing h hn⟩
  obtain ⟨i,hi,he⟩ := Upper71.projection_degree S hzp
  rw [hlen] at hi
  have hbound := Upper71.all_coordinates hc hF hi
  rw [he] at hbound
  have hzero : degree (link (link C x) z) y = 0 :=
    (co_symm (link C x) z y).trans hh
  have hsum := rest_length (link (link C x) z) y
  rw [← link_rest, hzero, Nat.add_zero] at hsum
  change degree S z = co C x z at hsum
  exact hsum ▸ hbound

#print axioms Upper71.last_coordinate
#print axioms local71
end A18
