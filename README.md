# A(18,6,5) · Can 70 codewords coexist?

**Luca Franco · Computational study · Updated 2 January 2027**

How many 18-bit strings with exactly five ones can we choose if every pair must differ in at least six positions?

**2 January 2027 · [Complete Lean 4 proof of A(18,6,5) = 69](lean-proof-2027-01-02/)**. The Lean kernel checks the lower bound, the reduction to 82 classes and the exclusion of 70 words. No open hypothesis, only the three standard axioms. An independent rebuild and expert review are still missing. [yaosio](https://github.com/lefttosolve2/open-math-agents/issues/357150) published a complete computational proof of the upper bound on 24 December 2026.

The sections below describe the earlier stages of this project and their status at the time.

**69 is known to be possible.** The extended search found no 70-word code in 65 supplied root cases. Whether those reductions and searches establish the exact maximum is open to review.

**30 December · [Supplement and verification files](supplement-2026-12-30/)**. An ordered certificate covers the original 65 starts. A further lemma on the first centre reduces them to 56. The [review note](supplement-2026-12-30/ATLAS-69-Review.pdf) describes the separate comparison of all 559,659 second links and an alternative final search. The proposed upper bound remains open for review.

**[Related bounds and downloads](related-bounds/)** · [A(19,6,5) ≤ 80](related-bounds/A19-6-5/) · [A(21,6,5) ≤ 117](related-bounds/A21-6-5/) · [A(27,8,6) ≤ 133](related-bounds/A27-8-6/) · [91 conditional examples on 19 points](related-bounds/A19-Examples/). Each proposed bound has its own review package.

[Reproduce the checks](audit-2026-12-21/CHECKS.md) · [Lean arguments](audit-2026-12-21/LinkBound70.lean) · [Check a small LRAT certificate](audit-2026-12-21/CHECKS.md#test-one-70-word-branch-first)

| Question | Evidence available here | Still needed |
| --- | --- | --- |
| Can we construct 69? | [Three Lean-checked examples](audit-2026-12-21/Hamming69.lean) | This proves the lower bound. |
| Can we exclude 72 and obtain ≤ 71? | [39,176 residual cases](audit-2026-12-21/expected71.json) re-solved by [direct exact cover](audit-2026-12-21/cover71.py) after local LRAT verification | Validate the reduction from arbitrary codes to these cases. |
| Can we exclude 70 and obtain exactly 69? | [65 roots and 208,817,218 third-link options](audit-2026-12-21/extended/terminal_counts.json) searched without the third K filter | Review the [ordered coverage proof](supplement-2026-12-30/A18-Supplement/coverage/) and certify the global exclusion. |

[Proposed upper bound of 71](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/2) · [Proposed exclusion of 70 codewords](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1)

Let A(n,d,w) denote the maximum size of a binary code of length n, minimum Hamming distance d and constant weight w. Equivalently, A(18,6,5) is the maximum size of a family of 5-subsets of an 18-element set with pairwise intersection at most two.

**Published literature baseline:** [Brouwer’s table of bounds for binary constant-weight codes](https://aeb.win.tue.nl/codes/Andw.html), checked 22 December 2026, lists 69 ≤ A(18,6,5) ≤ 72. The lower bound 69 is due to [Aw, Chee and Ling (2003), Six New Constant Weight Binary Codes, Ars Combinatoria 67, 313–318](https://combinatorialpress.com/ars-articles/volume-067-ars-articles/six-new-constant-weight-binary-codes/).

### Result 1 — Proposed A(18,6,5) ≤ 71: exclusion of 72 codewords

[21 December audit](audit-2026-12-21/) · Lean witnesses for 69, independent star coverage, residual CNF reconstruction and a replayable LRAT example. The full formal upper-bound proof remains open.

**Original dated fingerprint: 7 December 2026. Separate computational re-check log: 9 December 2026.**

The reported reduction classifies 48 leave graphs, restricts the anchor to 23 types and reduces 4,726,816 stars to 39,176 classes. The reported computations use CP-SAT and CaDiCaL with DRAT checking; a separate re-check uses a different encoding and Kissat with drat-trim. The published re-check log contains 39,176 distinct UNSAT_VERIFIED records.

**Status:** certificate-supported computation as documented, subject to correctness and completeness of the reduction and encoding; not peer-reviewed or formally verified end to end.

- [Result 1: full research record and review request](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/2)
- [Pinned original detailed proof and reproduction guide](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/README.md)
- [Re-check log](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/gegenpruefung/GEGENPRUEFUNG_VOLLSTAENDIG_PROTOKOLL.txt) · [Dated original archive fingerprint](https://github.com/LucaFrancoAtlas/a18-6-5-fingerabdruck)

### Result 2 — Proposed A(18,6,5) = 69: exclusion of 70 codewords

**Original public issue: 16 December 2026.**

The reported global search covers 65 roots without a 70-word witness. All 65 were reportedly replayed with the same programs and matching integer counters; 16 roots have additional comparison runs. If the reduction is exhaustive and the computation is correct, the known lower bound 69 makes the exact value 69. The package also contains three 69-word examples with distinct point-degree profiles.

**Review status.** A [separate run reported in the discussion](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1#issuecomment-8218127463) agrees on the aggregate counts. Its implementation is private. Independent expert review and a separately checkable certificate for the full exclusion remain open.

- [Result 2: full research record and review request](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1)
- [Pinned technical report](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/2026-12-16-A18-6-5/A18_6_5_Bericht.md) · [Short report](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/2026-12-16-A18-6-5/A18_6_5_Kurzbericht.pdf) · [Verification package](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/blob/3595d7bff5d10db0b4d6b1e6b57742c0c64737db/2026-12-16-A18-6-5/A18_6_5_Pruefpaket.zip)
- Recorded ZIP SHA-256: `d9f4d9e00b9352b04532f634be6ed8a4fe145255634e9cbc809503e0e8eaa250`

Neither result is claimed to be accepted by the literature or peer-reviewed. The original source, reports and historical documentation remain available at [the pinned commit](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/commit/3595d7bff5d10db0b4d6b1e6b57742c0c64737db). The extended checks above are documented separately from the historical runs.
