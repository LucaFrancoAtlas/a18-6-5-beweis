import Lookup
import A18.IndexData

/-!
Each page is the first projection of its independently checked chunk.
Looking up a missing page or row gives the first represented row.
-/
namespace AC
open A18 A18.CheckedIndex

private def view (c : Chunk) : List Code := c.rows.map Prod.fst

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pages_exact : pages = pieces.map view := rfl
private theorem backup_member : backup ∈ index := List.mem_of_getElem? (i := 0) rfl

private theorem lookup_all {α : Type} {P : α → Prop} {d : α} {xs : List α}
    (i : Nat) (hd : P d) (h : ∀ x ∈ xs, P x) : P (xs[i]?.getD d) := by
  cases he : xs[i]? with
  | none => exact hd
  | some x => exact h x (List.mem_of_getElem? he)

private theorem page_sound : ∀ p ∈ pages, ∀ F ∈ p, Represented F := by
  rw [pages_exact]
  intro p hp F hF
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact index_sound F (List.mem_flatMap.mpr ⟨c,hc,hF⟩)

theorem fetch_rep (i : Nat) : A18.Represented (AC.fetch i) := by
  have hb := index_sound backup backup_member
  have h0 : ∀ F ∈ [backup], Represented F := by
    intro F hF
    rwa [List.mem_singleton.mp hF]
  have h := lookup_all (P := fun p : List Code => ∀ F ∈ p, Represented F)
    (i / 96) h0 page_sound
  exact lookup_all (i % 96) hb h

#print axioms fetch_rep
end AC
