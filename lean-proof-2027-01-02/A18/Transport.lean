import A18.Projection
import A18.Classes

namespace A18
open GroupBound

def Reindex (p : List Nat) : Prop :=
  p.Perm (List.range 16) ∧ (strip common p).Perm common

-- Swapping two points of a triple preserves the partition.
example : Reindex [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by
  constructor <;> decide +kernel

/-- Only coverage is needed. No uniqueness or stabilizer count is assumed. -/
def Classification : Prop :=
  ∀ F, Family F → ∃ p R, Reindex p ∧ R ∈ classes ∧ (strip F p).Perm R

theorem Reindex.len {p : List Nat} (h : Reindex p) : p.length = 16 :=
  h.1.length_eq.trans List.length_range

theorem Reindex.iso {p : List Nat} (h : Reindex p) {a : Nat} (ha : a < 65536) (b : Nat) :
    meet (pack a p) (pack b p) = meet a b := by
  rw [projected h.len]
  have h16 : a.testBit 16 = false := Nat.testBit_lt_two_pow ha
  have h17 : a.testBit 17 = false := Nat.testBit_lt_two_pow (by omega)
  unfold inside
  rw [h.1.countP_eq]
  have de : List.range 18 = List.range 16 ++ [16,17] := by decide
  simp [meet,de,List.countP_append,Nat.testBit_and,h16,h17]

theorem Reindex.ok {p : List Nat} (h : Reindex p) {a : Nat} (ha : a < 65536) (b : Nat) :
    GroupBound.ok (pack a p) (pack b p) = GroupBound.ok a b := by
  simp only [GroupBound.ok,h.iso ha b]

theorem Reindex.triple {p : List Nat} (h : Reindex p) {t : Nat} (ht : t ∈ common) :
    ∃ i ∈ List.range 5, pack (7 <<< (3*i)) p = t := by
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp (h.2.symm.subset ht)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  exact ⟨i, hi, eq⟩

theorem Reindex.mapBlock {p : List Nat} (h : Reindex p) {w : Nat} (hw : Block w) :
    Block (pack w p) := by
  refine ⟨projected_lt h.len _, (h.iso hw.1 _).trans hw.2.1, ?_⟩
  intro i hi
  obtain ⟨j,hj,he⟩ := h.triple (List.mem_map.mpr ⟨i,hi,rfl⟩)
  rw [← he,h.iso hw.1]
  exact hw.2.2 _ hj

theorem Reindex.mapFamily {p : List Nat} (h : Reindex p) {F : Code} (hf : Family F) :
    Family (strip F p) := by
  refine ⟨(List.length_map _).trans hf.1, ?_, ?_⟩
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact h.mapBlock (hf.2.1 _ ha)
  · apply List.pairwise_map.mpr
    apply hf.2.2.imp_of_mem
    intro a b ha _ hab
    rwa [h.iso (hf.2.1 a ha).1]

theorem transport {p : List Nat} (h : Reindex p) {F G S R : Code}
    (hr : (strip F p).Perm R) (hg : Partners F G) (hs : Residual F G S) :
    Partners R (strip G p) ∧ Residual R (strip G p) (strip S p) := by
  refine ⟨⟨h.mapFamily hg.1, ?_⟩,(List.length_map _).trans hs.1, ?_, ?_⟩
  · intro g hgm r hrm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hgm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hr.symm.subset hrm)
    rw [h.ok (hg.1.2.1 _ ha).1]
    exact hg.2 a ha b hb
  · apply List.pairwise_map.mpr
    apply hs.2.1.imp_of_mem
    intro a b ha _ hab
    rwa [h.ok (hs.2.2 _ ha).1]
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hlt,hm,hf,hg'⟩ := hs.2.2 _ ha
    refine ⟨projected_lt h.len _, (h.iso hlt _).trans hm, ?_, ?_⟩
    · intro r hrm
      have hh : (strip (common ++ F) p).Perm (common ++ R) := by
        unfold strip
        rw [List.map_append]
        exact h.2.append hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hh.symm.subset hrm)
      rw [h.ok hlt]
      exact hf b hb
    · intro g hgm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hgm
      rw [h.ok hlt]
      exact hg' b hb

#print axioms transport
end A18
