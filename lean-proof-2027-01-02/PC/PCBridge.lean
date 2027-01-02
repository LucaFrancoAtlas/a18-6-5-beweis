import PCSound
import A18.Exhaustive
import A18.Deletion

/-! A partner search is valid only when both the domain and the tree are
checked. A total lookup function can be supplied independently. A finite
lookup list is also supported, with a fallback drawn from that list. -/
namespace PC
open A18

def lookup (rows : List Code) (fallback : Code) (i : Nat) : Code :=
  rows[i]?.getD fallback

example : lookup [[1],[2]] [1] 1 = [2] := by decide +kernel
example : lookup [[1],[2]] [1] 2 = [1] := by decide +kernel

theorem lookup_mem {rows : List Code} {fallback : Code} (hf : fallback ∈ rows) (i : Nat) :
    lookup rows fallback i ∈ rows := by
  unfold lookup
  cases h : rows[i]? with
  | none => exact hf
  | some row => exact List.mem_of_getElem? h

theorem partner_covered {F G : Code} {C U : Nat} {fetch : Nat → Code}
    (hg : good C U (allowed F) = true) (hc : Covered C fetch 15 U [])
    (hp : Partners F G) : ∃ i : Nat, G.Perm (fetch i) :=
  covered_sound hc hg (fun _ hw => (mem_allowed.mp hw).1)
    (partners_subset hp) hp.1.2.2 hp.1.1

theorem listed_of_root {F fallback : Code} {rows : List Code} {C U : Nat}
    (hg : good C U (allowed F) = true) (hc : Covered C (lookup rows fallback) 15 U [])
    (hf : fallback ∈ rows) : Listed F rows := by
  intro G hp
  obtain ⟨i,hi⟩ := partner_covered hg hc hp
  exact ⟨_,lookup_mem hf i,hi⟩

theorem partners_of_root {F : Code} {C U : Nat} {fetch : Nat → Code}
    (hfetch : ∀ i, Certified F (fetch i))
    (hg : good C U (allowed F) = true) (hc : Covered C fetch 15 U []) :
    ∀ T ∈ enumerate 15 (allowed F), ∃ G, T.Perm G ∧ Certified F G := by
  intro T ht
  obtain ⟨i,hi⟩ := partner_covered hg hc (enumerated_partner ht)
  exact ⟨fetch i,hi,hfetch i⟩

theorem partners_of_rows {F fallback : Code} {rows : List Code} {C U : Nat}
    (hg : good C U (allowed F) = true) (hc : Covered C (lookup rows fallback) 15 U [])
    (hf : fallback ∈ rows) (hv : Verified F rows) :
    ∀ T ∈ enumerate 15 (allowed F), ∃ G, T.Perm G ∧ Certified F G :=
  partners_of_root (fun i => hv _ (lookup_mem hf i)) hg hc

/-- Deleting a partner without leaving a permutation-equivalent row
prevents an accepted tree for the same matrix and reduced list. -/
theorem removed_breaks_root {F G fallback : Code} {rows : List Code} {C U : Nat}
    (hg : good C U (allowed F) = true) (hf : fallback ∈ rows)
    (hp : Partners F G) (he : ¬ ∃ B ∈ rows, G.Perm B) :
    ¬ Covered C (lookup rows fallback) 15 U [] :=
  fun hc => missing hp he (listed_of_root hg hc hf)

/-- To close the remaining second-link obligation, every listed class
requires its own checked matrix, coverage tree and certificate lookup. -/
theorem partners_of_roots
    (roots : ∀ F ∈ classes, ∃ (C U : Nat) (fetch : Nat → Code),
       good C U (allowed F) = true ∧ Covered C fetch 15 U [] ∧
       ∀ i, Certified F (fetch i)) : PartnerObligation := by
  intro F hF
  obtain ⟨C,U,fetch,hg,hc,hv⟩ := roots F hF
  exact partners_of_root hv hg hc

#print axioms listed_of_root
#print axioms partners_of_rows
#print axioms removed_breaks_root
#print axioms partners_of_roots
end PC
