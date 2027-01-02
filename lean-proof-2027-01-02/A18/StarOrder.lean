import A18.StarTypes
import A18.Normalize

namespace A18.StarTypes

private theorem pieces {w : Nat} {s : List Nat} (hw : w ∈ regs)
    (hs : s.Perm (coords w)) :
    s.Perm (tail3 (List.range 16) w) ∧ (tail3 (List.range 16) w).length = 3 ∧ s.length = 3 := by
  have hh : ∀ t ∈ regs, coords t = tail3 (List.range 16) t ∧
      (tail3 (List.range 16) t).length = 3 := by decide +kernel
  obtain ⟨he,hl⟩ := hh _ hw
  rw [he] at hs
  exact ⟨hs,hl,hs.length_eq.trans hl⟩

private theorem slot {w : Nat} {a s b p : List Nat}
    (hp : p.Perm (List.range 16)) (he : p = a ++ (s ++ b))
    (hs : s.Perm (tail3 (List.range 16) w)) (hl : (tail3 (List.range 16) w).length = 3) :
    pack w p = 7 <<< a.length := by
  rw [he] at hp ⊢
  exact Relabel.pack_middle List.nodup_range hp hs hl

-- Move just one coordinate inside the first regular triple.
example : pack 56 ([0,1,2] ++ [4,3,5] ++ List.range' 6 10) = 7 <<< 3 := by
  apply slot (a := [0,1,2]) (s := [4,3,5]) (b := List.range' 6 10)
  · decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel

/-- The order of the four non-initial triples, as well as the order
inside each of them, may be chosen independently. The initial triple
and coordinate 15 stay fixed pointwise. -/
theorem reorder {A B C D : Nat} {pa pb pc pd : List Nat}
    (h : [A,B,C,D].Perm regs) (ha : pa.Perm (coords A)) (hb : pb.Perm (coords B))
    (hc : pc.Perm (coords C)) (hd : pd.Perm (coords D)) :
    Reindex ([0,1,2] ++ pa ++ pb ++ pc ++ pd ++ [15]) := by
  let p := [0,1,2] ++ pa ++ pb ++ pc ++ pd ++ [15]
  have hm := h.flatMap_right coords
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm
  have hp : p.Perm (List.range 16) := by
    have H := (ha.append (hb.append (hc.append hd))).trans hm
    have H' := ((List.Perm.refl [0,1,2]).append H).append_right [15]
    rw [show List.range 16 = ([0,1,2] ++ regs.flatMap coords) ++ [15] by decide +kernel]
    simpa only [p,List.append_assoc] using H'
  obtain ⟨ta,la,sa⟩ := pieces (h.subset (by simp : A ∈ [A,B,C,D])) ha
  obtain ⟨tb,lb,sb⟩ := pieces (h.subset (by simp : B ∈ [A,B,C,D])) hb
  obtain ⟨tc,lc,sc⟩ := pieces (h.subset (by simp : C ∈ [A,B,C,D])) hc
  obtain ⟨td,ld,_⟩ := pieces (h.subset (by simp : D ∈ [A,B,C,D])) hd
  have h0 := slot (w := 7) (a := []) (s := [0,1,2])
    (b := pa ++ pb ++ pc ++ pd ++ [15]) hp (by simp [p]) (.refl _) (by decide)
  have hA := slot (a := [0,1,2]) (b := pb ++ pc ++ pd ++ [15]) hp (by simp [p]) ta la
  have hB := slot (a := [0,1,2] ++ pa) (b := pc ++ pd ++ [15]) hp (by simp [p]) tb lb
  have hC := slot (a := [0,1,2] ++ pa ++ pb) (b := pd ++ [15]) hp (by simp [p]) tc lc
  have hD := slot (a := [0,1,2] ++ pa ++ pb ++ pc) (b := [15]) hp (by simp [p]) td ld
  simp only [List.length_append,sa,sb,sc] at hB hC hD
  have he : strip [7,A,B,C,D] p = common := by
    simp only [strip,List.map_cons,List.map_nil,h0,hA,hB,hC,hD]
    rfl
  have hreg : [7,A,B,C,D].Perm common := h.cons 7
  have hip : (strip common p).Perm (strip [7,A,B,C,D] p) :=
    hreg.symm.map (fun w => pack w p)
  rw [he] at hip
  exact ⟨hp,hip⟩

#print axioms reorder
end A18.StarTypes
