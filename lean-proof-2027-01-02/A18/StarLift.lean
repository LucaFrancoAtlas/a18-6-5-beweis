import A18.StarColors
import A18.StarOrder
import A18.StarPaint
import A18.Witness

namespace A18.StarTypes

/-- An allowed coordinate order can map the star S to one of the
three concrete representatives, still fixing coordinate zero. -/
def Represented (S : Code) : Prop :=
  ∃ p, Reindex p ∧ p.head? = some 0 ∧ ∃ R ∈ Witness.reps, (strip S p).Perm R

private theorem join_rows {a b c d : Nat} {S : Code} {p cs : List Nat}
    (r : Rows a b c d) (hp : [a,b,c,d].Perm S) (hr : Reindex ([0,1,2] ++ p ++ [15]))
    (he : p.map (colour a b c d) = cs) {x : Nat}
    (ha : (misses a).length = 1+x) (hb : (misses b).length = 1+0)
    (hc : (misses c).length = 1+0) (hd : (misses d).length = 1+0)
    (hm : ∃ R ∈ Witness.reps, [paint 1 cs x,paint 2 cs 0,paint 3 cs 0,paint 4 cs 0].Perm R) :
    Represented S := by
  obtain ⟨R,hR,hm⟩ := hm
  have hh : ∀ i ∈ p, i ∈ List.range 16 ∧ 0 ≠ i := by
    intro i hi
    have hi' : i ∈ 1::2::(p ++ [15]) := by simp [hi]
    have hn := List.nodup_cons.mp (hr.1.nodup_iff.mpr List.nodup_range)
    exact ⟨hr.1.subset (List.mem_cons_of_mem _ hi'), fun e => hn.1 (e.symm ▸ hi')⟩
  have row {y w : Nat} (h : ∀ i ∈ p, w.testBit i = (colour a b c d i == y)) :
      p.map w.testBit = cs.map (fun k => k == y) := by
    rw [← he,List.map_map]
    exact List.map_congr_left h
  have h1 := paint_pack (r.blocks.1 a (by simp)) (r.zero _ (by simp)) ha
    (row (y:=1) (fun i hi => (r.criteria (hh _ hi).1 (hh _ hi).2).1))
  have h2 := paint_pack (r.blocks.1 b (by simp)) (r.zero _ (by simp)) hb
    (row (y:=2) (fun i hi => (r.criteria (hh _ hi).1 (hh _ hi).2).2.1))
  have h3 := paint_pack (r.blocks.1 c (by simp)) (r.zero _ (by simp)) hc
    (row (y:=3) (fun i hi => (r.criteria (hh _ hi).1 (hh _ hi).2).2.2.1))
  have h4 := paint_pack (r.blocks.1 d (by simp)) (r.zero _ (by simp)) hd
    (row (y:=4) (fun i hi => (r.criteria (hh _ hi).1 (hh _ hi).2).2.2.2))
  refine ⟨_,hr,rfl,R,hR,(hp.symm.map _).trans ?_⟩
  simp only [List.map_cons,List.map_nil,h1,h2,h3,h4]
  exact hm

private theorem join_groups {a b c d A B C D : Nat} {S : Code} {u v w z : List Nat}
    (r : Rows a b c d) (hp : [a,b,c,d].Perm S) (ht : [A,B,C,D].Perm regs)
    (hu : Matches a b c d A u) (hv : Matches a b c d B v)
    (hw : Matches a b c d C w) (hz : Matches a b c d D z)
    (hbnd : (u.length = 3 ∧ bounded u) ∧ (v.length = 3 ∧ bounded v) ∧
      (w.length = 3 ∧ bounded w) ∧ (z.length = 3 ∧ bounded z)) {x : Nat}
    (ha : (misses a).length = 1+x) (hb : (misses b).length = 1+0)
    (hc : (misses c).length = 1+0) (hd : (misses d).length = 1+0)
    (hm : ∃ R ∈ Witness.reps, [paint 1 (u++v++w++z) x,paint 2 (u++v++w++z) 0,
      paint 3 (u++v++w++z) 0,paint 4 (u++v++w++z) 0].Perm R) :
    Represented S := by
  obtain ⟨⟨lu,bu⟩,⟨lv,bv⟩,⟨lw,bw⟩,⟨lz,bz⟩⟩ := hbnd
  obtain ⟨pa,hpa,he1⟩ := r.column (ht.subset (by simp : A ∈ [A,B,C,D])) u lu bu hu
  obtain ⟨pb,hpb,he2⟩ := r.column (ht.subset (by simp : B ∈ [A,B,C,D])) v lv bv hv
  obtain ⟨pc,hpc,he3⟩ := r.column (ht.subset (by simp : C ∈ [A,B,C,D])) w lw bw hw
  obtain ⟨pd,hpd,he4⟩ := r.column (ht.subset (by simp : D ∈ [A,B,C,D])) z lz bz hz
  have hr : Reindex ([0,1,2] ++ (pa ++ pb ++ pc ++ pd) ++ [15]) := by
    simpa only [List.append_assoc] using reorder ht hpa hpb hpc hpd
  exact join_rows r hp hr (by simp only [List.map_append,he1,he2,he3,he4]) ha hb hc hd hm

private theorem regular_lift {S : Code} (h : Packing S)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) (hs : regular S) : Represented S := by
  obtain ⟨a,b,c,d,A,B,C,D,hp,ht,ha,hb,hc,hd⟩ := hs
  have hn := ht.nodup_iff.mpr (by decide : regs.Nodup)
  simp [List.nodup_cons] at hn
  have ht' : [D,C,B,A].Perm regs := by
    refine List.Perm.trans ?_ ht
    apply List.perm_iff_count.mpr
    intro k
    simp only [List.count_cons,List.count_nil]
    omega
  refine join_groups (u := [1, 2, 3]) (v := [1, 2, 4]) (w := [1, 3, 4]) (z := [2, 3, 4])
    (x := 0) (rows_of h h0 hp) hp ht' ?_ ?_ ?_ ?_ ?_
    (by rw [ha]; rfl) (by rw [hb]; rfl) (by rw [hc]; rfl) (by rw [hd]; rfl) ?_
  · simp [Matches,ha,hb,hc,hd]; grind only
  · simp [Matches,ha,hb,hc,hd]; grind only
  · simp [Matches,ha,hb,hc,hd]; grind only
  · simp [Matches,ha,hb,hc,hd]; grind only
  · unfold bounded; decide +kernel
  · exact ⟨[585, 4241, 9249, 18689], by decide +kernel, by decide +kernel⟩

private theorem shared_lift {S : Code} (h : Packing S)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) (hs : shared S) : Represented S := by
  obtain ⟨a,b,c,d,A,B,C,D,hp,ht,ha,hb,hc,hd⟩ := hs
  have hn := ht.nodup_iff.mpr (by decide : regs.Nodup)
  simp [List.nodup_cons] at hn
  have ht' : [B,D,C,A].Perm regs := by
    refine List.Perm.trans ?_ ht
    apply List.perm_iff_count.mpr
    intro k
    simp only [List.count_cons,List.count_nil]
    omega
  refine join_groups (u := [2, 3, 4]) (v := [2, 3, 1]) (w := [2, 4, 1]) (z := [3, 4, 0])
    (x := 1) (rows_of h h0 hp) hp ht' ?_ ?_ ?_ ?_ ?_
    (ha.length_eq) (by rw [hb]; rfl) (by rw [hc]; rfl) (by rw [hd]; rfl) ?_
  · simp [Matches,ha.mem_iff,hb,hc,hd]; grind only
  · simp [Matches,ha.mem_iff,hb,hc,hd]; grind only
  · simp [Matches,ha.mem_iff,hb,hc,hd]; grind only
  · simp [Matches,ha.mem_iff,hb,hc,hd]; grind only
  · unfold bounded; decide +kernel
  · exact ⟨[585, 4241, 9249, 35073], by decide +kernel, by decide +kernel⟩

private theorem repeated_lift {S : Code} (h : Packing S)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) (hs : repeated S) : Represented S := by
  obtain ⟨a,b,c,d,A,B,C,D,hp,ht,ha,hb,hc,hd⟩ := hs
  have hn := ht.nodup_iff.mpr (by decide : regs.Nodup)
  simp [List.nodup_cons] at hn
  have ht' : [A,B,D,C].Perm regs := by
    refine List.Perm.trans ?_ ht
    apply List.perm_iff_count.mpr
    intro k
    simp only [List.count_cons,List.count_nil]
    omega
  refine join_groups (u := [2, 3, 4]) (v := [2, 3, 4]) (w := [2, 3, 1]) (z := [4, 1, 0])
    (x := 1) (rows_of h h0 hp) hp ht' ?_ ?_ ?_ ?_ ?_
    (ha.length_eq) (by rw [hb]; rfl) (by rw [hc]; rfl) (by rw [hd]; rfl) ?_
  · simp [Matches,ha.mem_iff,hb,hc,hd]; grind only
  · simp [Matches,ha.mem_iff,hb,hc,hd]; grind only
  · simp [Matches,ha.mem_iff,hb,hc,hd]; grind only
  · simp [Matches,ha.mem_iff,hb,hc,hd]; grind only
  · unfold bounded; decide +kernel
  · exact ⟨[585, 1169, 4385, 43009], by decide +kernel, by decide +kernel⟩

/-- Every admissible four-block star is equivalent to one of the
three concrete stars. No list of labelled stars is needed. -/
theorem star_rep {S : Code} (h : Packing S) (hl : S.length = 4)
    (h0 : ∀ w ∈ S, w.testBit 0 = true) :
    ∃ p, Reindex p ∧ p.head? = some 0 ∧ ∃ R ∈ Witness.reps, (strip S p).Perm R := by
  rcases shape_cases h hl h0 with ha | hb | hc
  · exact regular_lift h h0 ha
  · exact shared_lift h h0 hb
  · exact repeated_lift h h0 hc

theorem star_at_zero (F : Code) (h : Family F) (h4 : degree F 0 = 4) :
    ∃ p, Reindex p ∧ p.head? = some 0 ∧ ∃ R ∈ Witness.reps, (strip (link F 0) p).Perm R :=
  star_rep ⟨fun _ hw => h.2.1 _ (List.mem_filter.mp hw).1,h.2.2.filter _⟩
    h4 (fun _ hw => (List.mem_filter.mp hw).2)

#print axioms star_rep
#print axioms star_at_zero
end A18.StarTypes
