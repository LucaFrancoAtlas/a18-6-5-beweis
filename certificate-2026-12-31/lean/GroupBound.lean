/-
Formal core of the certificate check. Lean 4, no Mathlib, no `sorry`, no `native_decide`.

`closed_sound`: if `closed pool cert` evaluates to `true` for the rebuilt candidate pool, then no 35
further words can be added to the fixed ones. The program at the end evaluates `closed` on files.
-/
namespace GroupBound

/-- Number of common points of two words given as 18-bit masks. -/
def meet (a b : Nat) : Nat :=
  (List.range 18).countP fun i => (a &&& b).testBit i

/-- Two words may occur in the same code iff they share at most two points. -/
def ok (a b : Nat) : Bool := meet a b ≤ 2

/-- A weighted group of words. -/
abbrev Group := Nat × List Nat

/-- Every two entries of a group, equal ones included, are incompatible. -/
def isGroup (g : List Nat) : Bool := g.all fun a => g.all fun b => !ok a b

/-- Total weight of the groups containing `w`. -/
def paid : List Group → Nat → Nat
  | [], _ => 0
  | (k, g) :: rest, w => (if w ∈ g then k else 0) + paid rest w

def cost : List Group → Nat
  | [] => 0
  | (k, _) :: rest => k + cost rest

/-- A code contains at most one word of a group. -/
theorem count_le_one (g : List Nat) (hg : isGroup g = true) :
    ∀ S : List Nat, S.Pairwise (fun a b => ok a b = true) → S.countP (· ∈ g) ≤ 1
  | [], _ => by simp
  | s :: S, h => by
    have ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have ih := count_le_one g hg S h2
    by_cases hs : s ∈ g
    · have h0 : S.countP (· ∈ g) = 0 := by
        rw [List.countP_eq_zero]
        intro t ht hgt
        have hgt : t ∈ g := by simpa using hgt
        have hbad := List.all_eq_true.mp (List.all_eq_true.mp hg s hs) t hgt
        rw [h1 t ht] at hbad
        exact absurd hbad (by simp)
      rw [List.countP_cons, h0]; simp [hs]
    · rw [List.countP_cons]; simp [hs]; simpa using ih

def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | s :: S => f s + total f S

theorem total_add (f g : Nat → Nat) (S : List Nat) :
    total (fun s => f s + g s) S = total f S + total g S := by
  induction S with
  | nil => rfl
  | cons s S ih => simp only [total, ih]; omega

theorem total_group (k : Nat) (g S : List Nat) :
    total (fun s => if s ∈ g then k else 0) S = k * S.countP (· ∈ g) := by
  induction S with
  | nil => simp [total]
  | cons s S ih =>
    rw [total, ih, List.countP_cons]
    by_cases h : s ∈ g <;> simp [h, Nat.mul_add, Nat.add_comm]

/-- A code pays every group at most once. -/
theorem total_paid_le (S : List Nat) (hS : S.Pairwise fun a b => ok a b = true) :
    ∀ gs : List Group, (∀ g ∈ gs, isGroup g.2 = true) → total (paid gs) S ≤ cost gs
  | [], _ => by
    have : ∀ T : List Nat, total (paid []) T = 0 := by
      intro T; induction T with
      | nil => rfl
      | cons t T ih => rw [total, ih]; rfl
    simp [this, cost]
  | (k, g) :: rest, h => by
    have ih := total_paid_le S hS rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 := count_le_one g (h (k, g) List.mem_cons_self) S hS
    have e : total (paid ((k, g) :: rest)) S
        = k * S.countP (· ∈ g) + total (paid rest) S := by
      rw [← total_group, ← total_add]; rfl
    have : k * S.countP (· ∈ g) ≤ k * 1 := Nat.mul_le_mul_left k h1
    rw [e, cost]; omega

theorem le_total (unit : Nat) (f : Nat → Nat) :
    ∀ S : List Nat, (∀ s ∈ S, unit ≤ f s) → S.length * unit ≤ total f S
  | [], _ => by simp [total]
  | s :: S, h => by
    have h1 := h s List.mem_cons_self
    have h2 := le_total unit f S fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons, Nat.succ_mul, total]; omega

/-- Weighted group bound. -/
theorem bound (gs : List Group) (hg : ∀ g ∈ gs, isGroup g.2 = true) (unit : Nat)
    (S : List Nat) (hS : S.Pairwise fun a b => ok a b = true)
    (hp : ∀ s ∈ S, unit ≤ paid gs s) : S.length * unit ≤ cost gs :=
  Nat.le_trans (le_total unit _ S hp) (total_paid_le S hS gs hg)

/-- All words with five points among 0..15. -/
def five : List Nat := (List.range 65536).filter fun w => meet w w == 5

/-- Words of `base` that are compatible with every word of `fixed`. -/
def fits (base fixed : List Nat) : List Nat := base.filter fun w => fixed.all fun f => ok w f

structure Cert where
  unit : Nat
  groups : List Group

/-- The executable check of one candidate pool. -/
def closed (pool : List Nat) (c : Cert) : Bool :=
  c.groups.all (fun g => isGroup g.2) &&
  pool.all (fun w => c.unit ≤ paid c.groups w) &&
  decide (cost c.groups < 35 * c.unit)

/-- Soundness. `first` holds the 20 words through one centre, `second` the 15 new ones through the
other. An accepted case has no 35 further words that are pairwise compatible, avoid both centres
and are compatible with all fixed words. -/
theorem closed_sound (first second : List Nat) (c : Cert)
    (h : closed (fits (fits five first) second) c = true) :
    ¬ ∃ S : List Nat, S.length = 35 ∧ S.Pairwise (fun a b => ok a b = true) ∧
      ∀ s ∈ S, s < 65536 ∧ meet s s = 5 ∧ (∀ f ∈ first, ok s f = true) ∧
        ∀ f ∈ second, ok s f = true := by
  rintro ⟨S, hl, hS, hm⟩
  simp only [closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hg, hp⟩, hc⟩ := h
  have hb := bound c.groups hg c.unit S hS fun s hs => by
    have ⟨h1, h2, h3, h4⟩ := hm s hs
    refine hp s ?_
    simp only [fits, five, List.mem_filter, List.mem_range, List.all_eq_true, beq_iff_eq]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [hl] at hb
  omega

#print axioms closed_sound

/-! ## Compiled driver
Parsing is unverified, but whatever it returns goes to `closed`. The driver also tests that each link is
a valid family G for F and that the list is strictly increasing. That the list is COMPLETE is not tested
here. It is exported by the Rust checker, which enumerates it. -/

def u (d : ByteArray) (i n : Nat) : Nat :=
  (List.range n).foldr (fun k a => a * 256 + (d.get! (i + k)).toNat) 0

partial def readWeighted (d : ByteArray) (pool : Array Nat) (m i : Nat) (acc : List Group) :
    List Group × Nat :=
  if m == 0 then (acc, i) else
    let size := u d (i + 4) 1
    let g := (List.range size).map fun k => pool[u d (i + 5 + 2 * k) 2]!
    readWeighted d pool (m - 1) (i + 5 + 2 * size) ((u d i 4, g) :: acc)

def readCert (d : ByteArray) (pool : Array Nat) (i : Nat) : Cert × Nat := Id.run do
  if u d i 1 != 255 then
    let mut a : Array (List Nat) := Array.replicate 256 []
    for k in [0:pool.size] do
      a := a.modify (u d (i + k) 1) (pool[k]! :: ·)
    return (⟨1, (a.toList.filter (· != [])).map fun g => (1, g)⟩, i + pool.size)
  let (gs, j) := readWeighted d pool (u d (i + 1) 2) (i + 3) []
  let least := pool.foldl (fun a w => min a (paid gs w)) (cost gs)
  return (⟨least, gs⟩, j)

end GroupBound

open GroupBound

/-- 15 four-element blocks on 0..15, pairwise sharing at most one point, at most one with every triple. -/
def isFamily (b : List Nat) : Bool :=
  b.length == 15 && b.all (fun w => decide (w < 65536) && meet w w == 4 &&
    (List.range 5).all fun i => decide (meet w (7 <<< (3 * i)) ≤ 1)) &&
  decide (b.Pairwise fun x y => meet x y ≤ 1)

def runClass (line certs links : String) : IO Nat := do
  let common := (List.range 5).map fun i => 7 <<< (3 * i) + 3 <<< 16
  let tokens := (line.splitOn " ").filter (· != "")
  let f := tokens.filterMap fun x => x.trimAscii.toString.toNat?
  unless f.length == tokens.length && isFamily f do throw <| IO.userError "bad class line"
  let base := fits five (common ++ f.map (· + 1 <<< 17))
  let c ← IO.FS.readBinFile certs
  let l ← IO.FS.readBinFile links
  unless l.size > 0 && l.size % 30 == 0 do throw <| IO.userError "bad link file"
  let mut i := 0
  let mut last : List Nat := []
  for n in [0:l.size / 30] do
    let b := (List.range 15).map fun k => u l (30 * n + 2 * k) 2
    unless isFamily b && b.all (fun x => f.all fun y => ok x y) && decide (last < b) do
      throw <| IO.userError s!"bad or unordered link {n}"
    last := b
    let pool := fits base (b.map (· + 1 <<< 16))
    let (cert, j) := readCert c pool.toArray i
    unless closed pool cert do throw <| IO.userError s!"REJECTED link {n}"
    i := j
  unless i == c.size do throw <| IO.userError "certificate length"
  return l.size / 30

/-- Runs classes START, START+STEP, ... and prints the number of accepted cases. -/
def main (args : List String) : IO Unit := do
  let [classes, certs, links, start, step] := args
    | throw <| IO.userError "usage: groupbound classes.txt CERT_DIR LINK_DIR START STEP"
  let some first := start.toNat? | throw <| IO.userError "START"
  let some width := step.toNat? | throw <| IO.userError "STEP"
  let lines := (← IO.FS.lines classes)
  unless lines.size == 82 && first < 82 && width > 0 do throw <| IO.userError "need 82 classes, START < 82, STEP > 0"
  let mut k := first
  let mut sum := 0
  while k < lines.size do
    let id := if k < 10 then s!"0{k}" else s!"{k}"
    let n ← runClass lines[k]! s!"{certs}/{id}.bin" s!"{links}/{id}.links"
    IO.println s!"class {k}: {n} cases accepted by the verified check"
    sum := sum + n
    k := k + width
  IO.println s!"ACCEPTED {sum}"
