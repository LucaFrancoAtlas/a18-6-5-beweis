import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Word := List (Fin 18)
abbrev Code := List Word

def wordValid (w : Word) : Prop := w.length = 5 ∧ w.Nodup
def wordOK (w : Word) : Bool := decide (w.length = 5) && decide w.Nodup
def compatible (a b : Word) : Prop := (a.filter (fun p => b.contains p)).length ≤ 2
def pairOK : Code → Bool
  | [] => true
  | a :: t => t.all (fun b => decide ((a.filter (fun p => b.contains p)).length ≤ 2)) && pairOK t

theorem pairOK_sound {c : Code} (h : pairOK c = true) : c.Pairwise compatible := by
  induction c with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    have hp : (t.all (fun b => decide ((a.filter (fun p => b.contains p)).length ≤ 2)) = true) ∧ pairOK t = true := by simpa [pairOK, Bool.and_eq_true] using h
    apply List.Pairwise.cons
    · intro b hb
      unfold compatible
      exact of_decide_eq_true ((List.all_eq_true.mp hp.1) b hb)
    · exact ih hp.2

def validCode (c : Code) : Prop := (∀ w ∈ c, wordValid w) ∧ c.Pairwise compatible

theorem wordOK_sound {w : Word} (h : wordOK w = true) : wordValid w := by
  simpa [wordOK, wordValid, Bool.and_eq_true] using h

theorem allWords_sound {c : Code} (h : c.all wordOK = true) : ∀ w ∈ c, wordValid w := by
  intro w hw
  exact wordOK_sound ((List.all_eq_true.mp h) w hw)

def witness0 : Code := [
  [1, 4, 10, 12, 17],
  [2, 3, 7, 10, 17],
  [2, 4, 6, 13, 17],
  [1, 5, 6, 9, 17],
  [0, 5, 7, 12, 17],
  [5, 10, 13, 15, 17],
  [0, 3, 8, 13, 17],
  [2, 8, 9, 12, 17],
  [3, 6, 11, 12, 17],
  [0, 4, 11, 15, 17],
  [1, 7, 11, 13, 17],
  [0, 6, 10, 14, 17],
  [1, 3, 14, 15, 17],
  [4, 7, 9, 14, 17],
  [5, 8, 11, 14, 17],
  [0, 1, 2, 16, 17],
  [3, 4, 5, 16, 17],
  [6, 7, 8, 16, 17],
  [9, 10, 11, 16, 17],
  [12, 13, 14, 16, 17],
  [1, 3, 7, 9, 16],
  [0, 5, 6, 11, 16],
  [1, 5, 8, 12, 16],
  [4, 6, 9, 12, 16],
  [0, 3, 10, 12, 16],
  [2, 7, 11, 12, 16],
  [2, 5, 9, 13, 16],
  [1, 4, 11, 14, 16],
  [1, 6, 10, 13, 16],
  [0, 8, 14, 15, 16],
  [3, 11, 13, 15, 16],
  [5, 7, 10, 14, 16],
  [2, 3, 6, 14, 16],
  [2, 4, 10, 15, 16],
  [0, 4, 7, 13, 16],
  [0, 1, 3, 4, 6],
  [0, 2, 6, 7, 9],
  [0, 4, 5, 8, 10],
  [0, 1, 9, 11, 12],
  [0, 6, 12, 13, 15],
  [0, 2, 10, 11, 13],
  [0, 3, 7, 11, 14],
  [0, 2, 4, 12, 14],
  [0, 1, 5, 13, 14],
  [0, 2, 3, 5, 15],
  [0, 1, 7, 10, 15],
  [1, 2, 4, 5, 7],
  [2, 3, 4, 8, 11],
  [1, 3, 5, 10, 11],
  [4, 6, 7, 10, 11],
  [2, 5, 6, 10, 12],
  [3, 5, 6, 7, 13],
  [6, 8, 9, 11, 13],
  [1, 2, 3, 12, 13],
  [7, 9, 10, 12, 13],
  [4, 5, 11, 12, 13],
  [1, 8, 9, 10, 14],
  [1, 6, 7, 12, 14],
  [3, 5, 9, 12, 14],
  [2, 7, 8, 13, 14],
  [3, 4, 10, 13, 14],
  [2, 9, 11, 14, 15],
  [1, 2, 6, 8, 15],
  [4, 5, 6, 14, 15],
  [5, 7, 8, 9, 15],
  [1, 4, 9, 13, 15],
  [3, 6, 9, 10, 15],
  [8, 10, 11, 12, 15],
  [3, 4, 7, 12, 15]
]

theorem witness0_size : witness0.length = 69 := by decide
theorem witness0_words : witness0.all wordOK = true := by decide
theorem witness0_pairs_check : pairOK witness0 = true := by decide
theorem witness0_pairs : witness0.Pairwise compatible := pairOK_sound witness0_pairs_check
theorem witness0_valid : validCode witness0 := ⟨allWords_sound witness0_words, witness0_pairs⟩
#print axioms witness0_valid

def witness1 : Code := [
  [2, 5, 10, 13, 17],
  [1, 5, 7, 12, 17],
  [1, 3, 8, 10, 17],
  [2, 8, 9, 12, 17],
  [0, 4, 8, 13, 17],
  [4, 10, 12, 15, 17],
  [3, 7, 13, 15, 17],
  [0, 5, 9, 15, 17],
  [0, 3, 11, 12, 17],
  [1, 6, 11, 13, 17],
  [2, 4, 7, 11, 17],
  [2, 3, 6, 14, 17],
  [1, 4, 9, 14, 17],
  [0, 7, 10, 14, 17],
  [8, 11, 14, 15, 17],
  [0, 1, 2, 16, 17],
  [3, 4, 5, 16, 17],
  [6, 7, 8, 16, 17],
  [9, 10, 11, 16, 17],
  [12, 13, 14, 16, 17],
  [1, 3, 6, 9, 16],
  [2, 4, 8, 10, 16],
  [0, 5, 7, 11, 16],
  [2, 5, 6, 12, 16],
  [0, 4, 9, 12, 16],
  [3, 7, 10, 12, 16],
  [1, 8, 11, 12, 16],
  [5, 8, 13, 15, 16],
  [0, 6, 10, 13, 16],
  [2, 7, 9, 14, 16],
  [2, 3, 11, 13, 16],
  [1, 5, 10, 14, 16],
  [4, 6, 11, 14, 16],
  [0, 3, 8, 14, 16],
  [1, 4, 7, 13, 16],
  [0, 1, 3, 5, 13],
  [2, 4, 6, 9, 13],
  [7, 8, 10, 11, 13],
  [0, 2, 7, 12, 13],
  [3, 6, 8, 12, 13],
  [1, 9, 10, 12, 13],
  [4, 5, 11, 12, 13],
  [5, 6, 7, 13, 14],
  [1, 2, 8, 13, 14],
  [3, 4, 10, 13, 14],
  [0, 9, 11, 13, 14],
  [0, 3, 4, 6, 7],
  [2, 3, 5, 7, 8],
  [0, 1, 7, 8, 9],
  [1, 2, 6, 7, 10],
  [0, 2, 3, 9, 10],
  [4, 5, 7, 9, 10],
  [5, 6, 8, 9, 11],
  [0, 1, 4, 10, 11],
  [1, 2, 3, 4, 12],
  [0, 5, 8, 10, 12],
  [0, 2, 4, 5, 14],
  [1, 3, 7, 11, 14],
  [0, 1, 6, 12, 14],
  [4, 7, 8, 12, 14],
  [3, 5, 9, 12, 14],
  [2, 10, 11, 12, 14],
  [6, 9, 10, 14, 15],
  [6, 7, 11, 12, 15],
  [3, 5, 10, 11, 15],
  [3, 4, 8, 9, 15],
  [1, 2, 9, 11, 15],
  [0, 2, 6, 8, 15],
  [1, 4, 5, 6, 15]
]

theorem witness1_size : witness1.length = 69 := by decide
theorem witness1_words : witness1.all wordOK = true := by decide
theorem witness1_pairs_check : pairOK witness1 = true := by decide
theorem witness1_pairs : witness1.Pairwise compatible := pairOK_sound witness1_pairs_check
theorem witness1_valid : validCode witness1 := ⟨allWords_sound witness1_words, witness1_pairs⟩
#print axioms witness1_valid

def witness2 : Code := [
  [0, 4, 9, 13, 17],
  [2, 3, 6, 13, 17],
  [2, 4, 7, 10, 17],
  [5, 10, 13, 15, 17],
  [1, 5, 6, 9, 17],
  [0, 5, 7, 12, 17],
  [1, 3, 8, 10, 17],
  [2, 8, 9, 15, 17],
  [0, 3, 11, 15, 17],
  [4, 6, 11, 12, 17],
  [1, 7, 11, 13, 17],
  [0, 6, 10, 14, 17],
  [1, 4, 14, 15, 17],
  [3, 7, 9, 14, 17],
  [5, 8, 11, 14, 17],
  [0, 1, 2, 16, 17],
  [3, 4, 5, 16, 17],
  [6, 7, 8, 16, 17],
  [9, 10, 11, 16, 17],
  [12, 13, 14, 16, 17],
  [2, 5, 7, 9, 16],
  [0, 3, 8, 9, 16],
  [1, 3, 6, 11, 16],
  [1, 4, 7, 12, 16],
  [2, 8, 10, 12, 16],
  [1, 9, 13, 15, 16],
  [3, 7, 10, 13, 16],
  [2, 3, 14, 15, 16],
  [1, 5, 10, 14, 16],
  [5, 11, 12, 15, 16],
  [0, 4, 10, 15, 16],
  [0, 7, 11, 14, 16],
  [4, 6, 9, 14, 16],
  [2, 4, 11, 13, 16],
  [0, 5, 6, 13, 16],
  [4, 5, 6, 8, 15],
  [0, 2, 3, 5, 10],
  [0, 1, 4, 5, 11],
  [5, 6, 7, 10, 11],
  [4, 5, 9, 10, 12],
  [1, 2, 5, 12, 13],
  [3, 5, 9, 11, 13],
  [0, 5, 9, 14, 15],
  [3, 5, 6, 12, 14],
  [4, 5, 7, 13, 14],
  [1, 3, 5, 7, 15],
  [0, 3, 4, 6, 7],
  [1, 2, 3, 4, 9],
  [0, 1, 7, 9, 10],
  [0, 2, 6, 9, 11],
  [3, 7, 8, 11, 12],
  [0, 2, 7, 8, 13],
  [1, 4, 6, 10, 13],
  [6, 8, 9, 12, 13],
  [0, 10, 11, 12, 13],
  [1, 2, 6, 8, 14],
  [3, 4, 10, 11, 14],
  [0, 2, 4, 12, 14],
  [1, 9, 11, 12, 14],
  [0, 1, 3, 13, 14],
  [2, 9, 10, 13, 14],
  [3, 6, 9, 10, 15],
  [2, 6, 7, 12, 15],
  [6, 11, 13, 14, 15],
  [4, 7, 9, 11, 15],
  [1, 2, 10, 11, 15],
  [7, 8, 10, 14, 15],
  [3, 4, 12, 13, 15],
  [0, 1, 8, 12, 15]
]

theorem witness2_size : witness2.length = 69 := by decide
theorem witness2_words : witness2.all wordOK = true := by decide
theorem witness2_pairs_check : pairOK witness2 = true := by decide
theorem witness2_pairs : witness2.Pairwise compatible := pairOK_sound witness2_pairs_check
theorem witness2_valid : validCode witness2 := ⟨allWords_sound witness2_words, witness2_pairs⟩
#print axioms witness2_valid

theorem code_exists_69 : ∃ c : Code, c.length = 69 ∧ validCode c :=
  ⟨witness0, witness0_size, witness0_valid⟩
#print axioms code_exists_69

-- Direct Hamming-space formulation, independent of the intersection check.
def bitWeight (w : Word) : Nat :=
  (List.ofFn (fun p : Fin 18 => w.contains p)).count true

def hammingDistance (a b : Word) : Nat :=
  (List.ofFn (fun p : Fin 18 => a.contains p != b.contains p)).count true

def minimumDistance (a b : Word) : Prop := 6 ≤ hammingDistance a b

def distOK : Code → Bool
  | [] => true
  | a :: t => t.all (fun b => decide (6 ≤ hammingDistance a b)) && distOK t

theorem distOK_sound {c : Code} (h : distOK c = true) : c.Pairwise minimumDistance := by
  induction c with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    have hp : (t.all (fun b => decide (6 ≤ hammingDistance a b)) = true) ∧ distOK t = true := by
      simpa [distOK, Bool.and_eq_true] using h
    apply List.Pairwise.cons
    · intro b hb
      unfold minimumDistance
      exact of_decide_eq_true ((List.all_eq_true.mp hp.1) b hb)
    · exact ih hp.2

def allWeightsOK (c : Code) : Bool := c.all (fun w => decide (bitWeight w = 5))

theorem allWeights_sound {c : Code} (h : allWeightsOK c = true) :
    ∀ w ∈ c, bitWeight w = 5 := by
  intro w hw
  unfold allWeightsOK at h
  exact of_decide_eq_true ((List.all_eq_true.mp h) w hw)

theorem direct69_weight0 : allWeightsOK witness0 = true := by decide
theorem direct69_dist0 : distOK witness0 = true := by decide
theorem direct69_weight1 : allWeightsOK witness1 = true := by decide
theorem direct69_dist1 : distOK witness1 = true := by decide
theorem direct69_weight2 : allWeightsOK witness2 = true := by decide
theorem direct69_dist2 : distOK witness2 = true := by decide

theorem hamming_code_exists69 :
    ∃ c : Code, c.length = 69 ∧ (∀ w ∈ c, bitWeight w = 5) ∧ c.Pairwise minimumDistance :=
  ⟨witness0, witness0_size, allWeights_sound direct69_weight0, distOK_sound direct69_dist0⟩

#print axioms hamming_code_exists69
#print axioms direct69_dist1
#print axioms direct69_dist2
