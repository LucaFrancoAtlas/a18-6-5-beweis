# What the checks establish · 22 December 2026

A single valid 70-word code would settle the existence question positively. A negative answer requires covering every possible code. Any larger code contains a 70-word subcode, so a complete exclusion together with the [69-word witness](Hamming69.lean) would establish **A(18,6,5) = 69**. That implication is conditional in `upper69`.

## Quick checks

Use a clean checkout preserving LF bytes, Python 3.11+ with assertions enabled and Lean 4.19.0. From this directory run

```sh
python check_report.py
lean LinkBound70.lean
lean Hamming69.lean
```

[check_report.py](check_report.py) checks the published report and source hashes, row counts, link totals and 2,346 pairwise distances of the control. It does not rerun the search. For a fresh computation see [Replay 70](REPLAY70.md). Both traversal directions share C code.

## Why the number 20 matters

Fix a coordinate and delete it from all words containing it. The resulting four-element blocks lie on 17 points. No pair can occur twice. A point in r blocks has 16 − 3r uncovered neighbours, so r ≤ 5. Call a point with r = 5 a leaf.

With 21 blocks there would be 84 incidences. At least 16 points would be leaves, since 17 × 4 + 16 = 84. Only 136 − 6 × 21 = 10 pairs would be uncovered. At least six must join two leaves.

| [Lean declaration](LinkBound70.lean) | Scope |
| --- | --- |
| `forcedSix` | Derives those six pairs from the explicit LinkData assumptions. |
| `outside_ten` | For two incidence predicates selecting five blocks each from at least 20, extracts ten blocks avoiding both points. |
| `linkBound` | Derives at most 20 blocks given LinkData and the exclusion of leaf-to-leaf pairs (R1). |
| `thresholds`, `select70` | Under the degree bound, any 11 marked positions contain a degree-20 point for 70 words. The corresponding thresholds for 71 and 72 are six and one. |

## Regenerate the two R1 checks

Copy [the original ZIP](../2026-12-16-A18-6-5/A18_6_5_Pruefpaket.zip) here as `source70.zip`. [The generator](generate_r1.py) checks the pinned archive hash before executing its r1_certificate.py definitions. It checks 22 labelled omission multisets and generates two separate Lean files. Use a writable directory and pass paths including the directory to Lean.

```sh
python generate_r1.py
lean ./R1Formal1.lean
lean ./R1Formal2.lean
```

The two models have 96 and 95 candidates and 1,326 and 1,305 conflicting pairs. Each theorem excludes selecting ten compatible candidates in that model. Both were checked locally, including direct LRAT replay. The generated source matches the checked source modulo line endings. These checks use native evaluation (`Lean.ofReduceBool`). The Python translation is outside the Lean proof.

**Review priority:** derive LinkData from the original code, prove every offending pair maps to one of these two encodings, and connect partner coverage to every root. The remaining search also needs a checkable exclusion proof. The Lean file does not establish those links.

## Separate check for 72 words

The [71 upper-bound audit](README.md) covers 4,726,816 stars with 39,176 representatives. A local rerun reconstructed all 39,176 CNFs, matched the archived hashes and accepted all 39,176 LRAT proofs with the compiled checker. The public example exercises one case. The full proof archive is local. This check targets 72 words and cannot by itself rule out 70.
