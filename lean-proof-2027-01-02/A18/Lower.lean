import A18.FastMeet

/-!
Hui Kheng Aw, Yeow Meng Chee and Alan C. H. Ling,
"Six New Constant Weight Binary Codes" (2003), Theorem 1 and Appendix A.
https://ymchee66.github.io/home/PDF/6cwc.pdf (PDF page 6, first matrix).
Each column is one binary word, in the order printed. Row 1 is bit 0,
row 18 is bit 17. All mathematical properties are checked in Lean.
-/

namespace A18
open GroupBound

private def checkColumns : Code → Bool
  | [] => true
  | a :: xs =>
    decide (a < 262144) && (meet a a == 5) && xs.all (fastOK a) && checkColumns xs

private theorem checkColumns_sound {C : Code} (h : checkColumns C = true) : Valid C := by
  induction C with
  | nil => simp [Valid]
  | cons a xs ih =>
    simp only [checkColumns, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, fastOK_eq] at h
    obtain ⟨⟨⟨ha, hw⟩, hp⟩, ht⟩ := h
    obtain ⟨hs, hpair⟩ := ih ht
    refine ⟨?_, List.pairwise_cons.mpr ⟨hp, hpair⟩⟩
    intro w hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact ⟨ha, hw⟩
    · exact hs w hm

-- The first two columns attain distance six. Repeating the first fails.
example : Valid [31, 227] := checkColumns_sound (by decide +kernel)
example : checkColumns [31, 31] = false := by decide +kernel

def acl69 : Code := [
  0b000000000000011111, 0b000000000011100011, 0b000000011100000011,
  0b000011100000000011, 0b011100000000000011, 0b000000100100100101,
  0b000100001001000101, 0b001001010000000101, 0b010010000010000101,
  0b001010001000100001, 0b000101000000101001, 0b010000010000110001,
  0b010000101000001001, 0b000001001010010001, 0b101000100000010001,
  0b000100110010000001, 0b010001000101000001, 0b000110000100010001,
  0b100010010001000001, 0b001000000110001001, 0b000001001000100110,
  0b010000110000000110, 0b001010000001000110, 0b000100000110000110,
  0b000100100000110010, 0b010010000100100010, 0b001000010000101010,
  0b010000001001010010, 0b000110001000001010, 0b101000001010000010,
  0b001001000100010010, 0b010001000010001010, 0b000101010001000010,
  0b000010010010010010, 0b100000000101001010, 0b001000000010110100,
  0b000110010000100100, 0b010000000001101100, 0b100010001000010100,
  0b000000011010001100, 0b011000001100000100, 0b000001100011000100,
  0b001100100000001100, 0b010101000000010100, 0b000011000100001100,
  0b000000010101010100, 0b000000111001100000, 0b000000001100111000,
  0b010100001010100000, 0b011001100000100000, 0b100010100010100000,
  0b100001000001110000, 0b000001010110100000, 0b101100000100100000,
  0b000101101100000000, 0b010011011000000000, 0b001001001001001000,
  0b001100011000010000, 0b000010001111000000, 0b100001110000001000,
  0b000010100001011000, 0b010000100110010000, 0b001010110100000000,
  0b110100100001000000, 0b001111000010000000, 0b100100000010011000,
  0b111010000000001000, 0b010100010100001000, 0b011000010011000000]

theorem acl69_valid : Valid acl69 :=
  checkColumns_sound (by decide +kernel)

theorem lower : ∃ C : Code, Valid C ∧ C.length = 69 :=
  ⟨acl69, acl69_valid, rfl⟩

theorem refute68 : ¬ ∀ C : Code, Valid C → C.length ≤ 68 := by
  intro h
  obtain ⟨C, hv, hl⟩ := lower
  have hb := h C hv
  rw [hl] at hb
  exact (by decide : ¬ 69 ≤ 68) hb

#print axioms lower
#print axioms refute68
end A18
