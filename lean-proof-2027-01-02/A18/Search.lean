import A18.FastMeet

/- A reflected search for compatible four-blocks. All pruning is justified
by a disjointness argument. The completeness proof also covers unsorted
input lists. Search order is irrelevant to the statement. -/
namespace A18
open GroupBound
namespace Search

abbrev compatible (a b : Nat) := meet a b ≤ 1

theorem flip {a b : Nat} (h : compatible a b) : compatible b a := by
  unfold compatible meet at *
  rwa [Nat.and_comm]

def takeColour : Code → Code → Code × Code
  | [], g => (g,[])
  | a::xs, g =>
    if !fastOne a a && g.all (fun b => !fastOne a b) then takeColour xs (a::g)
    else let v := takeColour xs g
         (v.1,a::v.2)

def pivots : Nat → Code → Code
  | 0, u => u
  | k+1, u => pivots k (takeColour u []).2

def branch (recall : Code → List Code) : Code → Code → List Code
  | [], _ => []
  | a::ps, u =>
    (recall (u.filter (fastOne a))).map (a :: ·) ++
      branch recall ps (u.filter (fun b => b != a))

example : takeColour [7,11,28] [] = ([11,7],[28]) := by decide +kernel
example : pivots 1 [7,11,28] = [28] := by decide +kernel

def Clash (g : Code) := ∀ a ∈ g, ∀ b ∈ g, ¬ compatible a b

theorem colour_spec (u g : Code) (h : Clash g) :
    Clash (takeColour u g).1 ∧ ∀ x ∈ u, x ∈ (takeColour u g).1 ∨ x ∈ (takeColour u g).2 := by
  suffices hi : ∀ a b : Code, Clash b → Clash (takeColour a b).1 ∧
      ∀ x ∈ a ++ b, x ∈ (takeColour a b).1 ∨ x ∈ (takeColour a b).2 from
    ⟨(hi _ _ h).1,fun x hx => (hi u g h).2 x (List.mem_append_left _ hx)⟩
  intro a
  induction a with
  | nil => intro b hb; exact ⟨hb,fun _ hm => Or.inl hm⟩
  | cons a xs ih =>
    intro b hb
    rw [takeColour]
    split
    · next ht =>
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',fastOne_eq,
        decide_eq_false_iff_not] at ht
      have hh : Clash (a::b) := by
        intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx' <;>
          rcases List.mem_cons.mp hy with rfl | hy'
        · exact ht.1
        · exact ht.2 _ hy'
        · exact fun he => ht.2 _ hx' (flip he)
        · exact hb _ hx' _ hy'
      refine ⟨(ih _ hh).1, ?_⟩
      intro x hx
      apply (ih _ hh).2 x
      simp only [List.mem_append,List.mem_cons] at hx ⊢
      rcases hx with (ha | ha) | ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inl ha
      · exact Or.inr (Or.inr ha)
    · refine ⟨(ih _ hb).1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr List.mem_cons_self
      · exact ((ih _ hb).2 x hx').imp_right (List.mem_cons_of_mem _)

theorem erase_head {S : Code} {a : Nat} (hp : S.Pairwise compatible) (ha : a ∈ S) :
    (∀ b ∈ S.erase a, compatible a b) ∧ (S.erase a).Pairwise compatible :=
  List.pairwise_cons.mp ((List.perm_cons_erase ha).pairwise hp flip)

theorem pivot_hits {k : Nat} {S U : Code} (hl : k < S.length)
    (hp : S.Pairwise compatible) (hs : S ⊆ U) : ∃ a ∈ S, a ∈ pivots k U := by
  induction k generalizing S U with
  | zero =>
    cases S with
    | nil => simp at hl
    | cons a S => exact ⟨a,List.mem_cons_self,hs List.mem_cons_self⟩
  | succ k ih =>
    let g := (takeColour U []).1
    let r := (takeColour U []).2
    have hg : Clash g ∧ ∀ x ∈ U, x ∈ g ∨ x ∈ r := colour_spec U [] (by simp [Clash])
    by_cases h : ∃ a ∈ S, a ∈ g
    · obtain ⟨a,ha,ha'⟩ := h
      obtain ⟨hc,he⟩ := erase_head hp ha
      have sub : S.erase a ⊆ r := by
        intro b hb
        exact (hg.2 _ (hs (List.mem_of_mem_erase hb))).resolve_left
          fun hbg => hg.1 _ ha' _ hbg (hc b hb)
      obtain ⟨b,hb,hb'⟩ := ih (by rw [List.length_erase_of_mem ha]; omega) he sub
      exact ⟨b,List.mem_of_mem_erase hb,hb'⟩
    · have sub : S ⊆ r := fun a ha =>
        (hg.2 _ (hs ha)).resolve_left fun hg' => h ⟨_,ha,hg'⟩
      exact ih (by omega) hp sub

theorem branch_complete {k : Nat} (recall : Code → List Code)
    (ih : ∀ {S U : Code}, S.length = k → S.Pairwise compatible → S ⊆ U →
      ∃ T ∈ recall U, S.Perm T)
    {ps U S : Code} (hl : S.length = k+1) (hp : S.Pairwise compatible)
    (hs : S ⊆ U) (hit : ∃ a ∈ S, a ∈ ps) :
    ∃ T ∈ branch recall ps U, S.Perm T := by
  induction ps generalizing U with
  | nil => simp at hit
  | cons a ps ip =>
    rw [branch]
    by_cases ha : a ∈ S
    · obtain ⟨hc,he⟩ := erase_head hp ha
      have sub : S.erase a ⊆ U.filter (fastOne a) := by
        intro b hb
        exact List.mem_filter.mpr ⟨hs (List.mem_of_mem_erase hb),
          by rw [fastOne_eq]; exact decide_eq_true (hc b hb)⟩
      obtain ⟨t,ht,ht'⟩ := ih (by rw [List.length_erase_of_mem ha]; omega) he sub
      exact ⟨a::t, List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩),
        (List.perm_cons_erase ha).trans (ht'.cons a)⟩
    · have sub : S ⊆ U.filter (fun b => b != a) := by
        intro b hb
        have hne : b ≠ a := by rintro rfl; contradiction
        exact List.mem_filter.mpr ⟨hs hb, bne_iff_ne.mpr hne⟩
      obtain ⟨b,hb,hb'⟩ := hit
      obtain ⟨t,ht,ht'⟩ := ip sub
        ⟨b,hb,(List.mem_cons.mp hb').resolve_left (by rintro rfl; contradiction)⟩
      exact ⟨t,List.mem_append_right _ ht,ht'⟩

end Search
open Search

def enumerate : Nat → Code → List Code
  | 0, _ => [[]]
  | k+1, U => branch (enumerate k) (pivots k U) U

example : enumerate 2 [7,11,28] = [[28,7],[28,11]] := by decide +kernel
example : enumerate 3 [7,11,28] = [] := by decide +kernel

theorem enumerate_complete {S U : Code} {k : Nat} (hl : S.length = k)
    (hp : S.Pairwise (fun a b => meet a b ≤ 1)) (hs : S ⊆ U) :
    ∃ T ∈ enumerate k U, S.Perm T := by
  induction k generalizing S U with
  | zero =>
    have he := List.length_eq_zero_iff.mp hl
    subst S
    exact ⟨[], List.mem_cons_self, .refl _⟩
  | succ k ih =>
    exact branch_complete (enumerate k) (fun h p s => ih h p s) hl hp hs
      (pivot_hits (by omega) hp hs)

#print axioms enumerate_complete
end A18
