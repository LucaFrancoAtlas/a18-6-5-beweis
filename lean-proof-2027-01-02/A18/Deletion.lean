import A18.SearchSound
import A18.Rows
import A18.Universes

namespace A18
namespace Search

theorem no_copy {U G : Code} {L R : List Code} {k : Nat}
    (hu : U.Nodup) (he : enumerate k U = L ++ G :: R) : ¬ ∃ B ∈ L ++ R, G.Perm B := by
  have hn := enumerate_unique k hu
  rw [he] at hn
  obtain ⟨_,hr,hcross⟩ := List.pairwise_append.mp hn
  rintro ⟨B,hb,hp⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact hcross B hb G List.mem_cons_self hp.symm
  · exact (List.pairwise_cons.mp hr).1 B hb hp

-- Both a first and a last deletion on the two-row search.
example : ¬ ∃ B ∈ [[28,11]], [28,7].Perm B :=
  no_copy (U := [7,11,28]) (k := 2) (L := []) (R := [[28,11]]) (by decide)
    (by decide +kernel)

example : ¬ ∃ B ∈ [[28,7]], [28,11].Perm B :=
  no_copy (U := [7,11,28]) (k := 2) (L := [[28,7]]) (R := []) (by decide)
    (by decide +kernel)
end Search

theorem enumerated_star {S : Code} (h : S ∈ enumerate 4 stars) :
    Packing S ∧ S.length = 4 ∧ ∀ w ∈ S, w.testBit 0 = true := by
  have hn : stars.Nodup := stars_sorted.imp (fun h => Nat.ne_of_lt h)
  obtain ⟨hl,hp,hs⟩ := enumerate_sound hn h
  exact ⟨⟨fun _ hw => (mem_stars.mp (hs hw)).1,hp⟩,hl,
    fun _ hw => (mem_stars.mp (hs hw)).2⟩

theorem enumerated_anchor {S T : Code} (h : Packing S) (hl : S.length = 4)
    (ht : T ∈ enumerate 11 (prolong S)) : Family (S ++ T) := by
  have hn : (prolong S).Nodup := (prolong_sorted S).imp (fun h => Nat.ne_of_lt h)
  obtain ⟨hl',hp,hs⟩ := enumerate_sound hn ht
  refine ⟨by rw [List.length_append,hl,hl'], ?_, List.pairwise_append.mpr ⟨h.2,hp,?_⟩⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h.1 _ hw
    · exact (mem_prolong.mp (hs hw)).1
  · intro a ha b hb
    exact Search.flip ((mem_prolong.mp (hs hb)).2.2 _ ha)

theorem allowed_nodup (F : Code) : (allowed F).Nodup :=
  (allowed_sorted F).imp (fun h => Nat.ne_of_lt h)

theorem enumerated_partner {F G : Code} (h : G ∈ enumerate 15 (allowed F)) :
    Partners F G := by
  obtain ⟨hl,hp,hs⟩ := enumerate_sound (allowed_nodup F) h
  exact ⟨⟨hl,fun _ hw => (mem_allowed.mp (hs hw)).1,hp⟩,
    fun _ hw => (mem_allowed.mp (hs hw)).2⟩

theorem listed_full (F : Code) : Listed F (enumerate 15 (allowed F)) :=
  fun _ h => enumerate_complete h.1.1 h.1.2.2 (partners_subset h)

/-- Every returned row is a partner; every partner appears exactly once,
where ordering the blocks is irrelevant. -/
theorem partners_iff_enumerated {F G : Code} :
    Partners F G ↔ ∃ B ∈ enumerate 15 (allowed F), G.Perm B := by
  refine ⟨listed_full F G, ?_⟩
  rintro ⟨B,hB,hp⟩
  have hb := enumerated_partner hB
  exact ⟨⟨hp.length_eq.trans hb.1.1,
      fun _ hw => hb.1.2.1 _ (hp.subset hw),hp.symm.pairwise hb.1.2.2 Search.flip⟩,
    fun _ hw => hb.2 _ (hp.subset hw)⟩

theorem distinct_partners (F : Code) :
    (enumerate 15 (allowed F)).Pairwise (fun a b => ¬a.Perm b) :=
  enumerate_unique 15 (allowed_nodup F)

/-- Delete any individual row, at any position in the actual search.
The resulting list provably cannot cover every partner of F. -/
theorem deletion_breaks_coverage {F G : Code} {L R : List Code}
    (he : enumerate 15 (allowed F) = L ++ G :: R) : ¬ Listed F (L ++ R) := by
  have hg : G ∈ enumerate 15 (allowed F) := by
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self
  exact missing (enumerated_partner hg) (Search.no_copy (allowed_nodup F) he)

#print axioms enumerated_star
#print axioms enumerated_anchor
#print axioms partners_iff_enumerated
#print axioms distinct_partners
#print axioms deletion_breaks_coverage
end A18
