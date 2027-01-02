import A18.Search

namespace A18
open GroupBound
namespace Search

theorem leftover {U g : Code} : (takeColour U g).2.Sublist U := by
  induction U generalizing g with
  | nil => exact .slnil
  | cons a U ih =>
    rw [takeColour]
    split
    · exact (ih (g := a::g)).cons _
    · exact (ih (g := g)).cons₂ _

theorem pivots_sublist (k : Nat) (U : Code) : (pivots k U).Sublist U := by
  induction k generalizing U with
  | zero => exact .refl _
  | succ k ih => exact (ih _).trans leftover

example : (pivots 1 [7,11,28]).Sublist [7,11,28] := pivots_sublist 1 _
example : (enumerate 2 [7,11,28]).Pairwise (fun a b => ¬a.Perm b) := by decide +kernel
example : (enumerate 1 [7,7]).Pairwise (fun a b => ¬a.Perm b) → False := by decide +kernel


/-- The order of the words has no meaning in the search.
Uniqueness therefore excludes even distinct permutations of the same row. -/
def Sound (k : Nat) (U : Code) (rows : List Code) : Prop :=
  (∀ T ∈ rows, T.length = k ∧ T.Pairwise compatible ∧ T ⊆ U) ∧
  rows.Pairwise (fun a b => ¬a.Perm b)

theorem branch_sound {k : Nat} {recall : Code → List Code}
    (ih : ∀ U : Code, U.Nodup → Sound k U (recall U))
    {ps U : Code} (hu : U.Nodup) (hn : ps.Nodup) (hs : ps ⊆ U) :
    Sound (k+1) U (branch recall ps U) := by
  induction ps generalizing U with
  | nil => simp [branch,Sound]
  | cons a ps ip =>
    obtain ⟨ha,hp⟩ := List.nodup_cons.mp hn
    have hau := hs List.mem_cons_self
    have hsub : ps ⊆ U.filter (fun b => b != a) := by
      intro b hb
      have hne : b ≠ a := by rintro rfl; contradiction
      exact List.mem_filter.mpr ⟨hs (List.mem_cons_of_mem _ hb), bne_iff_ne.mpr hne⟩
    obtain ⟨hl,hlp⟩ := ih (U.filter (fastOne a)) (hu.sublist List.filter_sublist)
    obtain ⟨hr,hrp⟩ := ip (hu.sublist List.filter_sublist) hp hsub
    rw [branch]
    constructor
    · intro T ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨t,ht0,rfl⟩ := List.mem_map.mp ht
        obtain ⟨h1,h2,h3⟩ := hl t ht0
        refine ⟨by rw [List.length_cons,h1], List.pairwise_cons.mpr ⟨?_,h2⟩, ?_⟩
        · intro b hb
          have he := (List.mem_filter.mp (h3 hb)).2
          rw [fastOne_eq] at he
          exact of_decide_eq_true he
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hau
          · exact (List.mem_filter.mp (h3 hb)).1
      · obtain ⟨h1,h2,h3⟩ := hr T ht
        exact ⟨h1,h2,fun _ hb => (List.mem_filter.mp (h3 hb)).1⟩
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr (hlp.imp fun h he => h he.cons_inv),hrp,?_⟩
      intro t ht r hr' he
      obtain ⟨t,ht0,rfl⟩ := List.mem_map.mp ht
      have ham := (hr r hr').2.2 (he.subset List.mem_cons_self)
      have hne := (List.mem_filter.mp ham).2
      simp at hne

theorem enum_sound {U : Code} (k : Nat) (hu : U.Nodup) : Sound k U (enumerate k U) := by
  induction k generalizing U with
  | zero => simp [enumerate,Sound]
  | succ k ih =>
    have hp := pivots_sublist k U
    exact branch_sound (recall := enumerate k) (fun _ h => ih h)
      hu (hu.sublist hp) hp.subset
end Search

theorem enumerate_sound {U T : Code} {k : Nat} (hu : U.Nodup) (ht : T ∈ enumerate k U) :
    T.length = k ∧ T.Pairwise (fun a b => meet a b ≤ 1) ∧ T ⊆ U :=
  (Search.enum_sound k hu).1 T ht

theorem enumerate_unique {U : Code} (k : Nat) (hu : U.Nodup) :
    (enumerate k U).Pairwise (fun a b => ¬a.Perm b) :=
  (Search.enum_sound k hu).2

#print axioms enumerate_sound
#print axioms enumerate_unique
end A18
