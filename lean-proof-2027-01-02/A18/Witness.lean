import A18.Transport
import A18.ClassValid

/-!
For a row with source B, target index i, and order p, the image of
point j of the target is p[j] in B. Thus strip B p is the target,
up to the order of its blocks. Both p and its effect on the five
distinguished triples are checked. The producer is not imported.
-/
namespace A18.Witness
open A18.ClassCheck

def reps : List Code :=
  [[585,1169,4385,43009], [585,4241,9249,18689], [585,4241,9249,35073]]

def reindexOK (p : Code) : Bool :=
  decide (p.Perm (List.range 16)) && decide ((strip common p).Perm common)

def rowOK (targets : List Code) (B p : Code) (i : Nat) : Bool :=
  reindexOK p && match targets[i]? with
    | none => false
    | some R => decide ((strip B p).Perm R)

theorem row_sound {targets : List Code} {B p : Code} {i : Nat}
    (h : rowOK targets B p i = true) :
    Reindex p ∧ ∃ R ∈ targets, (strip B p).Perm R := by
  simp only [rowOK, reindexOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have ht := h.2
  split at ht
  · contradiction
  · next R he =>
    exact ⟨R, List.mem_of_getElem? he, of_decide_eq_true ht⟩

-- A three-cycle tests the direction of the coordinate order.
example : rowOK [[1,4]] [1,2] [1,2,0,3,4,5,6,7,8,9,10,11,12,13,14,15] 0 = true := by
  decide +kernel
example : rowOK [[1,4]] [1,2] [2,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15] 0 = false := by
  decide +kernel
example : reindexOK [1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] = false := by decide +kernel
example : reindexOK [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15] = false := by decide +kernel

def starOK (S p : Code) (i : Nat) : Bool :=
  S.length == 4 && S.all blockOK && pairOK S && S.all (·.testBit 0) &&
  p.head? == some 0 && rowOK reps S p i

def anchorOK (F p : Code) (i : Nat) : Bool :=
  familyOK F && decide (link F 0 ∈ reps) && rowOK classes F p i

theorem star_sound {S p : Code} {i : Nat} (h : starOK S p i = true) :
    Reindex p ∧ p.head? = some 0 ∧ ∃ R ∈ reps, (strip S p).Perm R := by
  simp only [starOK, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨(row_sound h.2).1, h.1.2, (row_sound h.2).2⟩

theorem star_data {S p : Code} {i : Nat} (h : starOK S p i = true) :
    Packing S ∧ S.length = 4 ∧ ∀ w ∈ S, w.testBit 0 = true := by
  simp only [starOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hl, hb⟩, hp⟩, hz⟩, _⟩, _⟩ := h
  exact ⟨⟨fun _ hw => block_sound (hb _ hw), pair_sound hp⟩, hl, hz⟩

theorem anchor_sound {F p : Code} {i : Nat} (h : anchorOK F p i = true) :
    Reindex p ∧ ∃ R ∈ classes, (strip F p).Perm R :=
  by
    simp only [anchorOK, Bool.and_eq_true] at h
    exact row_sound h.2

theorem anchor_data {F p : Code} {i : Nat} (h : anchorOK F p i = true) :
    Family F ∧ link F 0 ∈ reps := by
  simp only [anchorOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨family_sound h.1.1, h.1.2⟩

-- Actual nonidentity rows of Anchors.txt. Each one is checked by reduction.

theorem row5 : starOK
    [585, 1169, 6401, 40993]
    [0, 1, 2, 6, 7, 8, 9, 10, 11, 3, 4, 5, 12, 13, 14, 15] 0 = true := by decide +kernel

theorem row283 : starOK
    [585, 5137, 10369, 16673]
    [0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11, 14, 12, 13, 15] 1 = true := by decide +kernel

theorem row150 : starOK
    [585, 4241, 9249, 51201]
    [0, 1, 2, 5, 3, 4, 10, 9, 11, 13, 12, 14, 6, 7, 8, 15] 2 = true := by decide +kernel

theorem row25244 : anchorOK
    [585, 1106, 2148, 4241, 5380, 6154, 8332, 8962, 9249, 16546, 16916, 18689, 37408, 43024, 50184]
    [1, 2, 0, 4, 3, 5, 10, 11, 9, 6, 7, 8, 12, 14, 13, 15] 0 = true := by decide +kernel

theorem row24695 : anchorOK
    [585, 674, 1108, 4241, 5378, 6240, 8976, 9249, 10376, 16652, 18450, 35073, 37380, 41026, 50304]
    [7, 6, 8, 3, 4, 5, 13, 12, 14, 11, 9, 10, 0, 1, 2, 15] 20 = true := by decide +kernel

theorem row27240 : anchorOK
    [585, 1298, 2212, 4241, 4896, 6154, 8460, 9249, 10320, 16482, 17544, 35073, 37952, 41474, 49172]
    [8, 7, 6, 4, 5, 3, 10, 9, 11, 1, 2, 0, 12, 13, 14, 15] 81 = true := by decide +kernel

#print axioms row_sound
#print axioms star_sound
#print axioms anchor_sound
end A18.Witness
