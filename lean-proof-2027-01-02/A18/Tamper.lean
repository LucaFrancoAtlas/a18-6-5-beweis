import A18.CheckAll

namespace A18.Audit

def totalRows (bs : List Batch) := (bs.map (fun b => b.rows.length)).sum

-- A minimal two-row batch. Keep both evidence kinds.
private def tinyPart : Code × Evidence := ([1], .partition [[31]])
private def tinyWeight : Code × Evidence := ([2], .weighted ⟨1,[(1,[47])]⟩)
example : totalRows [⟨[],[tinyPart,tinyWeight]⟩] = 2 := by decide +kernel
example : totalRows [⟨[],[tinyWeight]⟩] = 1 := by decide +kernel

private theorem split_sum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons n a ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

theorem drop_row_length {pre post : List Batch} {F : Code} {xs ys : List (Code × Evidence)}
    {row : Code × Evidence} :
    totalRows (pre ++ ⟨F, xs ++ row :: ys⟩ :: post) =
    totalRows (pre ++ ⟨F, xs ++ ys⟩ :: post) + 1 := by
  simp only [totalRows,List.map_append,List.map_cons,split_sum,List.sum_cons,
    List.length_append,List.length_cons]
  omega

/-- This number is determined by the search and the declared class list,
independently of the supplied rows and their certificates. -/
noncomputable def expectedRows :=
  (classes.map (fun F => (ordered (enumerate 15 (allowed F))).length)).sum

theorem batches_size {bs : List Batch} (h : batchesOK bs = true) :
    bs.length = 82 ∧ totalRows bs = expectedRows := by
  simp only [batchesOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  constructor
  · have hl := congrArg List.length h.1
    rwa [List.length_map,classes_length] at hl
  · unfold expectedRows totalRows
    rw [← h.1,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have hh := h.2 b hb
    simp only [checkBatch,exhaustive,Bool.and_eq_true,beq_iff_eq] at hh
    have hl := congrArg List.length hh.1
    rw [List.length_map] at hl
    simp only [Function.comp_apply]
    rw [hl]

theorem input_size {d : Input} (h : check d = true) :
    d.batches.length = 82 ∧ totalRows d.batches = expectedRows := by
  simp only [check,Bool.and_eq_true] at h
  exact batches_size h.2

/-- A single removed pair invalidates a previously accepted input, regardless
of which batch or row was chosen and of the type of the original evidence. -/
theorem remove_any_row {d : Input} (h : check d = true)
    {pre post : List Batch} {F : Code} {xs ys : List (Code × Evidence)}
    {row : Code × Evidence} (he : d.batches = pre ++ ⟨F, xs ++ row :: ys⟩ :: post) :
    check {d with batches := pre ++ ⟨F, xs ++ ys⟩ :: post} = false := by
  apply Bool.eq_false_iff.mpr
  intro h'
  have hh := (input_size h).2.trans (input_size h').2.symm
  rw [he,drop_row_length] at hh
  exact Nat.succ_ne_self _ hh

/-- The check also detects removal of a complete class. -/
theorem remove_any_batch {d : Input} (h : check d = true)
    {pre post : List Batch} {b : Batch} (he : d.batches = pre ++ b :: post) :
    check {d with batches := pre ++ post} = false := by
  apply Bool.eq_false_iff.mpr
  intro h'
  have hh := (input_size h).1.trans (input_size h').1.symm
  rw [he] at hh
  simp only [List.length_append,List.length_cons] at hh
  omega

#print axioms batches_size
#print axioms remove_any_row
#print axioms remove_any_batch
end A18.Audit
