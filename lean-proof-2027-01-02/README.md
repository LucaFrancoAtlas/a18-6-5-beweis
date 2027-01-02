# LLAtlas · A(18,6,5) = 69 in Lean 4

**Luca Franco · 2 January 2027 · open for review**

How many 18-bit words with exactly five ones can be chosen so that any two differ in at least six positions? This folder contains a complete Lean 4 proof that the answer is 69.

```lean
Packed.exact_value : A_18_6_5 = 69
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean 4.28.0. No Mathlib, no `sorry`, no `native_decide`, no added axioms and no open hypothesis.

## The statement

Please check this part first. Lean checks the proof, but only a reader can check that the statement says what it should. The definitions are in [`A18/Binary.lean`](A18/Binary.lean), [`A18/Reduction.lean`](A18/Reduction.lean) and [`A18/Number.lean`](A18/Number.lean):

```lean
abbrev BinaryWord := Fin 18 → Bool

def BinaryCode (C : List BinaryWord) : Prop :=
  C.Nodup ∧ (∀ w ∈ C, List.countP w (List.finRange 18) = 5) ∧
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 6 ≤ List.countP (fun i => a i != b i) (List.finRange 18)

def Maximum (m : Nat) : Prop :=
  (∃ B, BinaryCode B ∧ B.length = m) ∧ ∀ B, BinaryCode B → B.length ≤ m
```

`A_18_6_5` is the number that satisfies `Maximum`. Its existence is proved without using the value 69. (Shown in slightly condensed notation.)

## The proof

1. **69 is possible.** Lean checks the 69 words published by Aw, Chee and Ling (2003).
2. **70 reduces to 82 classes.** A code with 70 words has two points that lie in 20 words each and share five words. This leaves two families of 15 blocks and 35 further words. Up to relabelling there are 82 choices for the first family. Lean proves that the list is complete.
3. **Every class is closed.** For each class, a search tree runs over the second family. Each of its ends is closed by a weighted count:
   - 5,977,910 ends where 15 blocks can no longer fit
   - 681,509 ends where the 15 blocks are complete but 35 further words cannot fit

Checking these ends one by one would have needed roughly 300 GiB of compiled Lean files by our estimate. Here, many ends are packed side by side into one large natural number and the kernel checks them together. The correctness of this packing is proved in Lean (`exact/Lanes`, `Checker`, `Bounds`, `Glue`, `Special`). The compiled files take about 1.5 GB. Two ends in class 69 use individual certificates instead.

The files in `exact/tree` and `exact/bcert` are only suggestions from an external search. Wrong data can make the build fail, but cannot prove a false statement.

## Check it

Linux or WSL, Python 3, Lean 4.28.0 on the path. About 3.5 GB of memory per job in the last step.

```sh
python3 check.py build -j 2
python3 Extra/build_index.py -j 2
python3 stages.py classes -j 2
python3 stages.py partner02 -j 2
python3 stages.py ends -j 1
python3 exact/prove.py -j 2
```

The last step must end with `accepted for 69, rejected for 68`. It can be interrupted, and finished classes are kept. The whole build took 3 hours 37 minutes with two jobs.

## What was checked

- The whole proof was rebuilt from an empty build folder on 2 January 2027: [log](logs/full-rebuild-2027-01-02.txt).
- Damaged data for class 04 was rejected in all five tests: a lowered weight, a hidden open end, a missing block, a missing word and a changed start record.
- The separate checker `leanchecker` accepted the checking core, the main theorem and all modules of class 69.

## Limits

- `leanchecker` was not run on the other 81 classes.
- All builds were run by this project. An independent rebuild and a review by an expert are still missing.
- The proof relies on the Lean kernel and its built-in large-number arithmetic.

## Credit and related work

- **Lower bound:** [Aw, Chee and Ling, Six New Constant Weight Binary Codes (2003)](https://ymchee66.github.io/home/PDF/6cwc.pdf).
- **Earlier proof of the same upper bound:** [yaosio](https://github.com/lefttosolve2/open-math-agents/issues/357150) published a complete computational proof of A(18,6,5) ≤ 69 on 24 December 2026, with the same two-point reduction. The value is therefore not new here. This folder adds a proof checked by Lean.
- **Lean, ≤ 71:** [ekrenzke/constant-weight-codes](https://github.com/ekrenzke/constant-weight-codes).
- **Lean, ≥ 69:** [Flowdivs/constant-weight-lean4](https://github.com/Flowdivs/constant-weight-lean4).
- **Review of the earlier work in this repository:** [PRSadmin](https://github.com/PRSadmin/a18-6-5-verification).

On 2 January 2027 we searched for a public Lean proof of ≤ 69 or = 69 and found none. We may have missed one and would be glad to add it.

Built and checked with the LLAtlas verification framework.
