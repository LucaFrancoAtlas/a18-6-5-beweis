import ACMain
import Local71
import C00
import C01
import C02
import C03
import C04
import C05
import C06
import C07
import C08
import C09
import C10
import C11
import C12
import C13
import C14
import C15
import C16
import C17
import C18
import C19
import C20
import C21
import C22
import C23
import C24
import C25
import C26
import C27
import C28
import C29
import C30
import C31
import C32
import C33
import C34
import C35
import C36
import C37
import C38
import C39
import C40
import C41
import C42
import C43
import C44
import C45
import C46
import C47
import C48
import C49
import C50
import C51
import C52
import C53
import C54
import C55
import C56
import C57
import C58
import C59
import C60
import C61
import C62
import C63
import C64
import C65
import C66
import C67
import C68
import C69
import C70
import C71
import C72
import C73
import C74
import C75
import C76
import C77
import C78
import C79
import C80
import C81

/-! The exact value, without any remaining hypothesis. -/
namespace Packed
open A18 GroupBound

def Dead (F : Code) : Prop := ∀ G S, Partners F G → Residual F G S → False

/-- The search of one class starts from the empty record. -/
theorem dead {F : Code} {T : Tables} (h : Closed F T 0) : Dead F := fun G S hG hS =>
  h G S ⟨hG,fun _ hq => Upper71.all_coordinates classification_complete hG.1 hq⟩ hS (holds_zero T G)

theorem dead_nil : ∀ F ∈ ([] : List Code), Dead F := by simp
theorem dead_cons {F R : Code} {l : List Code} (h : Dead R) (e : F = R) (t : ∀ X ∈ l, Dead X) :
    ∀ X ∈ F::l, Dead X := by
  intro X hX
  rcases List.mem_cons.mp hX with rfl | hX
  · exact e ▸ h
  · exact t X hX

def found : List Code := [C00.F,C01.F,C02.F,C03.F,C04.F,C05.F,C06.F,C07.F,C08.F,C09.F,C10.F,C11.F,C12.F,C13.F,C14.F,C15.F,C16.F,C17.F,C18.F,C19.F,C20.F,C21.F,C22.F,C23.F,C24.F,C25.F,C26.F,C27.F,C28.F,C29.F,C30.F,C31.F,C32.F,C33.F,C34.F,C35.F,C36.F,C37.F,C38.F,C39.F,C40.F,C41.F,C42.F,C43.F,C44.F,C45.F,C46.F,C47.F,C48.F,C49.F,C50.F,C51.F,C52.F,C53.F,C54.F,C55.F,C56.F,C57.F,C58.F,C59.F,C60.F,C61.F,C62.F,C63.F,C64.F,C65.F,C66.F,C67.F,C68.F,C69.F,C70.F,C71.F,C72.F,C73.F,C74.F,C75.F,C76.F,C77.F,C78.F,C79.F,C80.F,C81.F]
theorem found_eq : found = classes := by decide +kernel
theorem all_dead : ∀ F ∈ found, Dead F :=
  dead_cons (dead C00.closed) rfl (
  dead_cons (dead C01.closed) rfl (
  dead_cons (dead C02.closed) rfl (
  dead_cons (dead C03.closed) rfl (
  dead_cons (dead C04.closed) rfl (
  dead_cons (dead C05.closed) rfl (
  dead_cons (dead C06.closed) rfl (
  dead_cons (dead C07.closed) rfl (
  dead_cons (dead C08.closed) rfl (
  dead_cons (dead C09.closed) rfl (
  dead_cons (dead C10.closed) rfl (
  dead_cons (dead C11.closed) rfl (
  dead_cons (dead C12.closed) rfl (
  dead_cons (dead C13.closed) rfl (
  dead_cons (dead C14.closed) rfl (
  dead_cons (dead C15.closed) rfl (
  dead_cons (dead C16.closed) rfl (
  dead_cons (dead C17.closed) rfl (
  dead_cons (dead C18.closed) rfl (
  dead_cons (dead C19.closed) rfl (
  dead_cons (dead C20.closed) rfl (
  dead_cons (dead C21.closed) rfl (
  dead_cons (dead C22.closed) rfl (
  dead_cons (dead C23.closed) rfl (
  dead_cons (dead C24.closed) rfl (
  dead_cons (dead C25.closed) rfl (
  dead_cons (dead C26.closed) rfl (
  dead_cons (dead C27.closed) rfl (
  dead_cons (dead C28.closed) rfl (
  dead_cons (dead C29.closed) rfl (
  dead_cons (dead C30.closed) rfl (
  dead_cons (dead C31.closed) rfl (
  dead_cons (dead C32.closed) rfl (
  dead_cons (dead C33.closed) rfl (
  dead_cons (dead C34.closed) rfl (
  dead_cons (dead C35.closed) rfl (
  dead_cons (dead C36.closed) rfl (
  dead_cons (dead C37.closed) rfl (
  dead_cons (dead C38.closed) rfl (
  dead_cons (dead C39.closed) rfl (
  dead_cons (dead C40.closed) rfl (
  dead_cons (dead C41.closed) rfl (
  dead_cons (dead C42.closed) rfl (
  dead_cons (dead C43.closed) rfl (
  dead_cons (dead C44.closed) rfl (
  dead_cons (dead C45.closed) rfl (
  dead_cons (dead C46.closed) rfl (
  dead_cons (dead C47.closed) rfl (
  dead_cons (dead C48.closed) rfl (
  dead_cons (dead C49.closed) rfl (
  dead_cons (dead C50.closed) rfl (
  dead_cons (dead C51.closed) rfl (
  dead_cons (dead C52.closed) rfl (
  dead_cons (dead C53.closed) rfl (
  dead_cons (dead C54.closed) rfl (
  dead_cons (dead C55.closed) rfl (
  dead_cons (dead C56.closed) rfl (
  dead_cons (dead C57.closed) rfl (
  dead_cons (dead C58.closed) rfl (
  dead_cons (dead C59.closed) rfl (
  dead_cons (dead C60.closed) rfl (
  dead_cons (dead C61.closed) rfl (
  dead_cons (dead C62.closed) rfl (
  dead_cons (dead C63.closed) rfl (
  dead_cons (dead C64.closed) rfl (
  dead_cons (dead C65.closed) rfl (
  dead_cons (dead C66.closed) rfl (
  dead_cons (dead C67.closed) rfl (
  dead_cons (dead C68.closed) rfl (
  dead_cons (dead C69.closed) rfl (
  dead_cons (dead C70.closed) rfl (
  dead_cons (dead C71.closed) rfl (
  dead_cons (dead C72.closed) rfl (
  dead_cons (dead C73.closed) rfl (
  dead_cons (dead C74.closed) rfl (
  dead_cons (dead C75.closed) rfl (
  dead_cons (dead C76.closed) rfl (
  dead_cons (dead C77.closed) rfl (
  dead_cons (dead C78.closed) rfl (
  dead_cons (dead C79.closed) rfl (
  dead_cons (dead C80.closed) rfl (
  dead_cons (dead C81.closed) rfl (dead_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem no70 {C : Code} (h : Valid C) (hl : C.length = 70) : False := by
  obtain ⟨F,hF,G,S,hG,hS⟩ := reduction_complete h hl
  exact all_dead F (found_eq ▸ hF) G S hG hS

theorem upper (C : Code) (h : Valid C) : C.length ≤ 69 := by
  by_cases hl : 70 ≤ C.length
  · exact (no70 (C := C.take 70)
      ⟨fun _ hw => h.1 _ ((List.take_sublist _ C).subset hw), h.2.sublist (List.take_sublist _ C)⟩
      (by rw [List.length_take]; omega)).elim
  · omega

theorem upper_binary (B : List BinaryWord) (hB : BinaryCode B) : B.length ≤ 69 := by
  have h := upper _ ((valid_map_iff B).mpr hB)
  rwa [List.length_map] at h

theorem maximum : Maximum 69 := ⟨binary_lower,upper_binary⟩

/-- A(18,6,5) = 69. -/
theorem exact_value : A_18_6_5 = 69 := (value_iff _).mpr maximum

#print A18.BinaryCode
#print A18.Maximum
#check upper_binary
#print axioms upper_binary
#check exact_value
#print axioms exact_value
end Packed
