import A18.Marked
import A18.Transport

namespace A18
namespace Relabel

def idx (p : List Nat) (i : Nat) : Nat := p[i]?.getD 0

def compose (p q : List Nat) : List Nat := q.map (idx p)

example : compose [1,0] [1,0] = [0,1] := by decide
example : pack (pack 2 [1,0]) [1,0] = 2 := by decide

theorem bit_head (w i : Nat) (p : List Nat) : (pack w (i::p)).testBit 0 = w.testBit i := by
  rw [Nat.testBit_zero,pack]
  cases hi : w.testBit i <;> simp <;> omega

theorem bit_idx (w : Nat) {p : List Nat} {i : Nat} (hi : i < p.length) :
    (pack w p).testBit i = w.testBit (idx p i) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons j p ih =>
    cases i with
    | zero => exact bit_head w j p
    | succ i =>
      have hd : pack w (j::p) / 2 = pack w p := by
        rw [pack]; split <;> omega
      rw [Nat.testBit_succ,hd]
      exact ih (by simpa using hi)

theorem pack_compose (w : Nat) {p q : List Nat} (h : ∀ i ∈ q, i < p.length) :
    pack (pack w p) q = pack w (compose p q) := by
  induction q with
  | nil => rfl
  | cons i q ih =>
    have he : compose p (i :: q) = idx p i :: compose p q := rfl
    rw [he,pack,pack, bit_idx w (h i List.mem_cons_self),
        ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem strip_compose (F : Code) {p q : List Nat} (h : ∀ i ∈ q, i < p.length) :
    strip (strip F p) q = strip F (compose p q) := by
  unfold strip
  rw [List.map_map]
  exact List.map_congr_left (fun w _ => pack_compose w h)

theorem compose_range (p : List Nat) : compose p (List.range p.length) = p := by
  unfold compose
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map, List.getElem_range]
  simp [idx,List.getElem?_eq_getElem hj]

theorem degree_head (F : Code) (x : Nat) (p : List Nat) :
    degree (strip F (x :: p)) 0 = degree F x := by
  simp only [degree, link, strip, List.filter_map, Function.comp_def, bit_head, List.length_map]

-- Move point 2 to the front of a three-point system.
example : degree (strip [3,5,6] [2,0,1]) 0 = 2 := by
  rw [degree_head]
  decide
example : strip (strip [1,2] [1,0]) [1,0] = [1,2] := by
  rw [strip_compose _ (by decide)]
  decide

/-- Cyclically permute the five triples and rotate their coordinates.
The isolated point 15 stays fixed. The resulting order starts with x. -/
def spinTail (x : Nat) : List Nat :=
  ((List.range' 1 14).map
    (fun i => 3 * ((i/3 + x/3) % 5) + ((i + x) % 3))) ++ [15]

example : Reindex (4 :: spinTail 4) := by
  constructor <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem spin : ∀ x ∈ List.range 15, Reindex (x :: spinTail x) := by
  unfold Reindex
  decide +kernel
end Relabel

/-- The order convention for composition is to apply p first and q second. -/
theorem composeReindex {p q : List Nat} (hp : Reindex p) (hq : Reindex q) :
    ∃ r, Reindex r ∧ ∀ F, strip (strip F p) q = strip F r := by
  have hb : ∀ i ∈ q, i < p.length := by
    intro i hi
    rw [hp.len]
    exact List.mem_range.mp (hq.1.subset hi)
  refine ⟨Relabel.compose p q, ⟨?_, ?_⟩, fun F => Relabel.strip_compose F hb⟩
  · have H := hq.1.map (Relabel.idx p)
    have he := Relabel.compose_range p
    rw [hp.len] at he
    change (Relabel.compose p q).Perm (Relabel.compose p (List.range 16)) at H
    exact (he ▸ H : (Relabel.compose p q).Perm p).trans hp.1
  · rw [← Relabel.strip_compose common hb]
    exact (hp.2.map (fun w => pack w q)).trans hq.2

theorem moveZero {F : Code} (h : Family F) :
    ∃ p, Reindex p ∧ degree (strip F p) 0 = 4 := by
  obtain ⟨x,hx,h4⟩ := exists_marked h
  exact ⟨_, Relabel.spin x hx, (Relabel.degree_head _ _ _).trans h4⟩

/-- Checking only families with degree four at coordinate zero suffices.
No separate count of stabilizers is needed for this implication. -/
theorem classification_at_zero
    (h : ∀ F, Family F → degree F 0 = 4 →
      ∃ p R, Reindex p ∧ R ∈ classes ∧ (strip F p).Perm R) : Classification := by
  intro F hF
  obtain ⟨p,hp,h4⟩ := moveZero hF
  obtain ⟨q,R,hq,hR,he⟩ := h _ (hp.mapFamily hF) h4
  obtain ⟨r,hr,hc⟩ := composeReindex hp hq
  rw [hc] at he
  exact ⟨r,R,hr,hR,he⟩

#print axioms composeReindex
#print axioms moveZero
#print axioms classification_at_zero
end A18
