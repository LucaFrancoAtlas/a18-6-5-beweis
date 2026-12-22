import Lean

namespace Replay70
-- A row gives the point, its degree and whether the root list covers it.
structure Row where
  point : Fin 18
  degree : Nat
  covered : Bool

def total (xs : List Row) := (xs.map Row.degree).sum
def hits (xs : List Row) := (xs.filter Row.covered).length

theorem capacity (xs : List Row)
    (cap : ∀ x ∈ xs, x.degree ≤ 20)
    (miss : ∀ x ∈ xs, x.covered = true → x.degree ≠ 20) :
    total xs + hits xs ≤ 20 * xs.length := by
  induction xs with
  | nil => simp [total, hits]
  | cons a t ih =>
    have h := cap a (by simp)
    have m := miss a (by simp)
    have b := ih (fun x hx => cap x (by simp [hx]))
                 (fun x hx => miss x (by simp [hx]))
    cases e : a.covered <;> simp [total, hits, e] at b m ⊢ <;> omega

-- The anchor contributes at most 20 of the 350 incidences.
theorem coveredPartner70 (xs : List Row) (anchor : Nat)
    (size : xs.length = 17) (bound : anchor ≤ 20)
    (inc : 350 ≤ anchor + total xs)
    (cap : ∀ x ∈ xs, x.degree ≤ 20)
    (cover : 11 ≤ hits xs) :
    ∃ x ∈ xs, x.covered = true ∧ x.degree = 20 := by
  by_cases h : ∃ x ∈ xs, x.covered = true ∧ x.degree = 20
  · exact h
  · have b := capacity xs cap (fun x hx hc hd => h ⟨x, hx, hc, hd⟩)
    omega

#print axioms coveredPartner70
end Replay70

namespace Replay70
abbrev Word := Fin 18 → Bool
def wt (w : Word) (ps : List (Fin 18)) := (ps.filter w).length
def deg (C : List Word) (p : Fin 18) := (C.filter (fun w => w p)).length
def rows (C : List Word) (ps : List (Fin 18)) (f : Fin 18 → Bool) :=
  ps.map (fun p => Row.mk p (deg C p) (f p))

theorem addWord (C : List Word) (ps : List (Fin 18)) (f : Fin 18 → Bool) (w : Word) :
    total (rows (w::C) ps f) = wt w ps + total (rows C ps f) := by
  induction ps with
  | nil => simp [total, rows, wt]
  | cons p t ih =>
    cases e : w p <;> simp [total, rows, wt, deg, e] at ih ⊢ <;> omega

theorem count (C : List Word) (ps : List (Fin 18)) (f : Fin 18 → Bool)
    (hw : ∀ w ∈ C, wt w ps = 5) :
    total (rows C ps f) = 5*C.length := by
  induction C with
  | nil =>
    clear hw
    induction ps with
    | nil => rfl
    | cons p t ih => simp [total, rows, deg] at ih ⊢; exact ih
  | cons w t ih =>
    rw [addWord, hw w (by simp), ih (fun v hv => hw v (by simp [hv])), List.length_cons]
    omega

theorem pick (C : List Word) (ps : List (Fin 18)) (f : Fin 18 → Bool)
    (n : ps.length = 18) (hw : ∀ w ∈ C, wt w ps = 5)
    (cap : ∀ p, deg C p ≤ 20)
    (budget : 360 < 5*C.length + (ps.filter f).length) :
    ∃ p ∈ ps, f p = true ∧ deg C p = 20 := by
  by_cases h : ∃ p ∈ ps, f p = true ∧ deg C p = 20
  · exact h
  · have a : ∀ x ∈ rows C ps f, x.degree ≤ 20 := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact cap p
    have b : ∀ x ∈ rows C ps f, x.covered = true → x.degree ≠ 20 := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact fun hf hd => h ⟨p, hp, hf, hd⟩
    have eq : hits (rows C ps f) = (ps.filter f).length := by
      clear n hw budget h a b
      induction ps with
      | nil => rfl
      | cons p t ih => cases e : f p <;> simp [hits, rows, e] at ih ⊢ <;> omega
    have q := capacity _ a b
    rw [count C ps f hw, eq] at q
    simp only [rows, List.length_map, n] at q
    omega
#print axioms pick
end Replay70

namespace Replay70
def points := List.finRange 18
theorem thresholds (C : List Word) (f : Fin 18 → Bool)
    (hw : ∀ w ∈ C, wt w points = 5) (cap : ∀ p, deg C p ≤ 20)
    (h : (70 ≤ C.length ∧ 11 ≤ (points.filter f).length) ∨
         (71 ≤ C.length ∧ 6 ≤ (points.filter f).length) ∨
         (72 ≤ C.length ∧ 1 ≤ (points.filter f).length)) :
    ∃ p ∈ points, f p = true ∧ deg C p = 20 :=
  pick C points f (by simp [points]) hw cap (by omega)

def code (C : List Word) :=
  (∀ w ∈ C, wt w points = 5) ∧
  C.Pairwise (fun u v => wt (fun p => u p != v p) points ≥ 6)

theorem upper69 (exclude : ∀ D : List Word, code D → D.length ≠ 70)
    (C : List Word) (hc : code C) : C.length ≤ 69 := by
  by_cases h : C.length ≤ 69
  · exact h
  · have sub := List.take_sublist 70 C
    have ok : code (C.take 70) :=
      ⟨fun w hw => hc.1 w (sub.subset hw), hc.2.sublist sub⟩
    exact False.elim (exclude _ ok (by rw [List.length_take]; omega))
#print axioms thresholds
#print axioms upper69
end Replay70

namespace Replay70
-- Each entry counts blocks through one of the 17 points of a link.
def leaves (rs : List Nat) := (rs.filter (fun r => r == 5)).length

theorem leafLower (rs : List Nat) (cap : ∀ r ∈ rs, 3*r ≤ 16) :
    rs.sum ≤ 4*rs.length + leaves rs := by
  induction rs with
  | nil => simp [leaves]
  | cons a t ih =>
    have ha := cap a (by simp)
    have ht := ih (fun r hr => cap r (by simp [hr]))
    by_cases h : a = 5 <;> simp [leaves,h] at ht ⊢ <;> omega

-- Missing pairs are labelled with the two endpoint replication numbers.
def ends (es : List (Nat × Nat)) := es.flatMap (fun e => [e.1,e.2])
theorem leafUpper (es : List (Nat × Nat))
    (r1 : ∀ e ∈ es, e.1 = 5 → e.2 ≠ 5) :
    leaves (ends es) ≤ es.length := by
  induction es with
  | nil => simp [leaves,ends]
  | cons a t ih =>
    have ha := r1 a (by simp)
    have ht := ih (fun e he => r1 e (by simp [he]))
    by_cases h : a.1 = 5 <;> by_cases k : a.2 = 5 <;>
      simp [leaves,ends,h,k] at ht ⊢ <;> omega

def stubs (rs : List Nat) := rs.flatMap (fun r => List.replicate (16-3*r) r)
theorem leafStubs (rs : List Nat) : leaves (stubs rs) = leaves rs := by
  induction rs with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a = 5
    · simp [leaves,stubs,h] at ih ⊢ <;> omega
    · have z : ∀ n : Nat, (List.replicate n a).filter (fun r => r == 5) = [] := by
        intro n
        induction n with
        | zero => rfl
        | succ n hn => simp [List.replicate_succ,h,hn]
      simp [leaves,stubs,List.filter_append,z,h] at ih ⊢ <;> omega

structure LinkData (m : Nat) where
  rs : List Nat
  es : List (Nat × Nat)
  size : rs.length = 17
  inc : rs.sum = 4*m
  cap : ∀ r ∈ rs, 3*r ≤ 16
  pairs : es.length + 6*m = 136
  matchEnds : (ends es).Perm (stubs rs)


theorem linkBound {m : Nat} (d : LinkData m) (r1 : ∀ e ∈ d.es, e.1 = 5 → e.2 ≠ 5) : m ≤ 20 := by
  have a := leafLower d.rs d.cap
  have b := leafUpper d.es r1
  have c : leaves (ends d.es) = leaves (stubs d.rs) :=
    (d.matchEnds.filter (fun r => r == 5)).length_eq
  rw [c, leafStubs] at b
  rw [d.size,d.inc] at a
  have p := d.pairs
  omega

theorem select70 (C : List Word) (hc : code C) (n : 70 ≤ C.length)
    (links : ∀ p, LinkData (deg C p))
    (r1 : ∀ p, ∀ e ∈ (links p).es, e.1 = 5 → e.2 ≠ 5)
    (f : Fin 18 → Bool) (cover : 11 ≤ (points.filter f).length) :
    ∃ p ∈ points, f p = true ∧ deg C p = 20 :=
  thresholds C f hc.1 (fun p => linkBound (links p) (r1 p)) (Or.inl ⟨n,cover⟩)
#print axioms linkBound
#print axioms select70
end Replay70

namespace Replay70
def bad (es : List (Nat × Nat)) :=
  (es.filter (fun e => e.1 == 5 && e.2 == 5)).length

theorem excess (es : List (Nat × Nat)) :
    leaves (ends es) ≤ es.length + bad es := by
  induction es with
  | nil => simp [leaves,ends,bad]
  | cons a t ih =>
    by_cases h : a.1 = 5 <;> by_cases k : a.2 = 5 <;>
      simp [leaves,ends,bad,h,k] at ih ⊢ <;> omega

theorem forcedSix (d : LinkData 21) : 6 ≤ bad d.es := by
  have a := leafLower d.rs d.cap
  have b := excess d.es
  have c : leaves (ends d.es) = leaves (stubs d.rs) :=
    (d.matchEnds.filter (fun r => r == 5)).length_eq
  rw [c, leafStubs] at b
  rw [d.size,d.inc] at a
  have p := d.pairs
  omega
#print axioms forcedSix
end Replay70

namespace Replay70
-- Removing both five-block stars leaves at least ten blocks.
theorem outside_count {α : Type} (xs : List α) (a b : α → Bool) :
    xs.length ≤ (xs.filter a).length + (xs.filter b).length +
      (xs.filter (fun x => (!a x && !b x))).length := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    cases ha : a x <;> cases hb : b x <;> simp [ha,hb] <;> omega

theorem outside_ten {α : Type} (xs : List α) (a b : α → Bool)
    (n : 20 ≤ xs.length) (ha : (xs.filter a).length = 5)
    (hb : (xs.filter b).length = 5) :
    ∃ ys : List α, ys.Sublist xs ∧ ys.length = 10 ∧
      ∀ x ∈ ys, a x = false ∧ b x = false := by
  let zs := xs.filter (fun x => (!a x && !b x))
  have h := outside_count xs a b
  have hz : 10 ≤ zs.length := by unfold zs; omega
  have sub := List.take_sublist 10 zs
  refine ⟨zs.take 10, sub.trans (List.filter_sublist), ?_, ?_⟩
  · rw [List.length_take]; omega
  · intro x hx
    have q := (List.mem_filter.mp (sub.subset hx)).2
    simpa using q
#print axioms outside_ten
end Replay70

namespace Replay70

def distOn (u v : Word) (ps : List (Fin 18)) :=
  wt (fun p => u p != v p) ps

theorem eraseWeight (w : Word) (p : Fin 18) (ps : List (Fin 18)) (hp : p ∈ ps) :
    wt w ps = wt w (ps.erase p) + (if w p then 1 else 0) := by
  induction ps with
  | nil => simp at hp
  | cons a t ih =>
    by_cases h : a = p
    · subst a
      cases e : w p <;> simp [wt,e]
    · have ht := ih (by simpa [h, Ne.symm h] using hp)
      cases e : w a <;> simp [wt, List.erase_cons, h, Ne.symm h, e] at ht ⊢ <;> omega

-- Coordinates outside ps are ignored. The distance forces distinct restrictions.
def Bound17 : Prop :=
  ∀ (ps : List (Fin 18)) (D : List Word), ps.Nodup → ps.length = 17 →
    (∀ w ∈ D, wt w ps = 4) →
    D.Pairwise (fun u v => 6 ≤ distOn u v ps) → D.length ≤ 20

theorem shorten (C : List Word) (hc : code C) (p : Fin 18)
    (bound : Bound17) : deg C p ≤ 20 := by
  have all : ∀ i : Fin 18, i ∈ points := by decide
  have hp := all p
  let D := C.filter (fun w => w p)
  apply bound (points.erase p) D
  · have nd : points.Nodup := by decide
    exact nd.erase p
  · rw [List.length_erase_of_mem hp]; simp [points]
  · intro w hw
    obtain ⟨hm, he⟩ := List.mem_filter.mp hw
    have e := eraseWeight w p points hp
    rw [hc.1 w hm, he] at e
    simp at e
    omega
  · have h : D.Pairwise (fun u v => 6 ≤ distOn u v points) :=
      hc.2.sublist List.filter_sublist
    apply h.imp_of_mem
    intro u v hu hv hd
    have eu := (List.mem_filter.mp hu).2
    have ev := (List.mem_filter.mp hv).2
    unfold distOn at *
    rw [eraseWeight _ p points hp] at hd
    simpa [eu,ev] using hd

theorem johnson72 (C : List Word) (hc : code C) (bound : Bound17) :
    C.length ≤ 72 := by
  by_cases h : C.length ≤ 72
  · exact h
  have ex := pick C points (fun _ => false) (by simp [points]) hc.1
    (fun p => shorten C hc p bound) (by omega)
  simp at ex
#print axioms shorten
#print axioms johnson72
end Replay70
namespace Replay70
theorem allSaturated72 (C : List Word) (hc : code C) (bound : Bound17)
    (n : C.length = 72) (p : Fin 18) : deg C p = 20 := by
  have one : ∀ i : Fin 18, (points.filter (fun x => x == i)).length = 1 := by decide
  obtain ⟨q, _, he, hd⟩ := thresholds C (fun x => x == p) hc.1
    (fun x => shorten C hc x bound) (Or.inr (Or.inr ⟨by omega, by rw [one]; decide⟩))
  have eq : q = p := by simpa using he
  exact eq ▸ hd

theorem upper71 (bound : Bound17)
    (reject : ∀ D : List Word, code D → D.length = 72 →
      (∀ p, deg D p = 20) → False)
    (C : List Word) (hc : code C) : C.length ≤ 71 := by
  have h := johnson72 C hc bound
  by_cases e : C.length = 72
  · exact False.elim (reject C hc e (allSaturated72 C hc bound e))
  · omega

theorem selectFrom17 (C : List Word) (hc : code C) (bound : Bound17)
    (n : 70 ≤ C.length) (f : Fin 18 → Bool)
    (cover : 11 ≤ (points.filter f).length) :
    ∃ p ∈ points, f p = true ∧ deg C p = 20 :=
  thresholds C f hc.1 (fun p => shorten C hc p bound) (Or.inl ⟨n,cover⟩)
#print axioms allSaturated72
#print axioms upper71
#print axioms selectFrom17
end Replay70
