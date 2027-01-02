import A18.Exhaustive
namespace A18.CheckedIndex
open Witness

structure Chunk where
  rows : List (Code × Code × Nat)
  len : rows.length = 96
  checked : rows.all (fun r => rowOK classes r.1 r.2.1 r.2.2) = true

def contents (cs : List Chunk) := cs.flatMap fun c => c.rows.map Prod.fst

theorem contents_length (cs : List Chunk) : (contents cs).length = cs.length * 96 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [contents,List.flatMap_cons,List.length_append,List.length_map,c.len,
      List.length_cons] at ih ⊢
    omega

theorem contents_sound (cs : List Chunk) : ∀ F ∈ contents cs, Represented F := by
  intro F hF
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hF
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hp,R,hR,he⟩ := row_sound (List.all_eq_true.mp c.checked _ hr)
  exact ⟨r.2.1,R,hp,hR,he⟩

#print axioms contents_sound
end A18.CheckedIndex
