import A18.Exhaustive
import A18.KernelOrder

/-! A single executable Boolean obligation for the entire reduction.
The data type contains rows, permutations and certificates. It contains
no assumed counts, oracle results, candidate sets or proof fields. -/
namespace A18.Audit
open GroupBound Witness

structure WitnessRow where
  src : Code
  p : Code
  target : Nat

def anchors : List Code := reps.flatMap fun r =>
  (enumerate 11 (prolong r)).map (r ++ ·)

def starsOK (d : List WitnessRow) : Bool :=
  (ordered (enumerate 4 stars) == d.map WitnessRow.src) &&
  d.all fun v => starOK v.src v.p v.target

def anchorsOK (d : List WitnessRow) : Bool :=
  (ordered anchors == d.map WitnessRow.src) &&
  d.all fun v => anchorOK v.src v.p v.target

theorem stars_sound {d : List WitnessRow} (h : starsOK d = true) : StarObligation := by
  simp only [starsOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  intro S hs
  obtain ⟨t,ht,he⟩ := in_ordered hs
  rw [h.1] at ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hp,hz,R,hR,hr⟩ := star_sound (h.2 v hv)
  exact ⟨v.p,hp,hz,R,hR,(he.map _).trans hr⟩

theorem anchors_sound {d : List WitnessRow} (h : anchorsOK d = true) : AnchorObligation := by
  simp only [anchorsOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  intro R hr T ht
  have hm : R ++ T ∈ anchors := List.mem_flatMap.mpr
    ⟨R,hr,List.mem_map.mpr ⟨T,ht,rfl⟩⟩
  obtain ⟨f,hf,he⟩ := in_ordered hm
  rw [h.1] at hf
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hp,B,hb,hm'⟩ := anchor_sound (h.2 v hv)
  exact ⟨v.p,B,hp,hb,(he.map _).trans hm'⟩

inductive Evidence where
  | partition (groups : List Code)
  | weighted (c : Cert)

def Evidence.accepts (e : Evidence) (pool : Code) :=
  match e with
  | .partition groups => plain pool groups
  | .weighted c => closedFast pool c

example : (Evidence.partition [[31,47]]).accepts [31,47] = true := by decide +kernel
example : (Evidence.partition [[31]]).accepts [31,47] = false := by decide +kernel
example : (Evidence.weighted ⟨2,[(2,[31,47])]⟩).accepts [31,47] = true := by decide +kernel

theorem evidence_sound {F G : Code} {e : Evidence}
    (h : e.accepts (candidates F G) = true) : Certified F G := by
  cases e with
  | partition _ => exact plain_cell rfl h
  | weighted _ => exact weighted_cell rfl h

structure Batch where
  first : Code
  rows : List (Code × Evidence)

def exhaustive (b : Batch) :=
  ordered (enumerate 15 (allowed b.first)) == b.rows.map Prod.fst

def validated (b : Batch) :=
  let u := base b.first
  b.rows.all fun r => r.2.accepts (fitsFast u r.1)

def checkBatch (b : Batch) := exhaustive b && validated b

theorem batch_sound {b : Batch} (h : checkBatch b = true) :
    ∀ T ∈ enumerate 15 (allowed b.first), ∃ G, T.Perm G ∧ Certified b.first G := by
  simp only [checkBatch,exhaustive,validated,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  intro T ht
  obtain ⟨g,hg,he⟩ := in_ordered ht
  rw [h.1] at hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  exact ⟨r.1,he,evidence_sound (h.2 r hr)⟩

def batchesOK (d : List Batch) : Bool :=
  (d.map Batch.first == classes) && d.all checkBatch

theorem batches_sound {d : List Batch} (h : batchesOK d = true) : PartnerObligation := by
  simp only [batchesOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  intro F hf
  rw [← h.1] at hf
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
  exact batch_sound (h.2 _ hb)

structure Input where
  starRows : List WitnessRow
  anchorRows : List WitnessRow
  batches : List Batch

def check (d : Input) :=
  starsOK d.starRows && anchorsOK d.anchorRows && batchesOK d.batches

theorem check_sound (d : Input) (h : check d = true) : Maximum 69 := by
  obtain ⟨⟨hs,ha⟩,hb⟩ : (starsOK d.starRows = true ∧ anchorsOK d.anchorRows = true) ∧
      batchesOK d.batches = true := by simpa only [check,Bool.and_eq_true] using h
  exact maximum_from_search (stars_sound hs) (anchors_sound ha) (batches_sound hb)

#check check_sound
#print axioms check_sound
end A18.Audit
