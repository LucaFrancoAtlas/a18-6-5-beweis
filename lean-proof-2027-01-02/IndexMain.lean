import A18.IndexData
import A18.Number

namespace A18.CheckedIndex
open Audit

theorem cover_by_index {L : List Code} (h : ∀ F ∈ L, Represented F)
    (e : ordered anchors = L) : AnchorObligation := by
  intro R hr T ht
  have hm : R ++ T ∈ anchors := List.mem_flatMap.mpr
    ⟨R,hr,List.mem_map.mpr ⟨T,ht,rfl⟩⟩
  obtain ⟨f,hf,he⟩ := in_ordered hm
  obtain ⟨p,B,hp,hb,hb'⟩ := h f (e ▸ hf)
  exact ⟨p,B,hp,hb,(he.map _).trans hb'⟩

/-- All 8,832 supplied relabellings have individual kernel checks.
The equality below concerns exhaustion of the search, not validity of
the supplied relabellings. -/
theorem maximum_from_index {b : List Batch}
    (e : ordered anchors = index) (hb : batchesOK b = true) : Maximum 69 :=
  maximum_from_search stars_proved (cover_by_index index_sound e) (batches_sound hb)

theorem value_from_index {b : List Batch}
    (e : ordered anchors = index) (hb : batchesOK b = true) : A_18_6_5 = 69 :=
  (value_iff _).mpr (maximum_from_index e hb)

#print axioms lower_numeric
#print axioms not_68
#check value_from_index
#print axioms value_from_index
#check maximum_from_index
#print axioms maximum_from_index
end A18.CheckedIndex
