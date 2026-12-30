# A proposed upper bound for A(19,6,5)

**Luca Franco · AI-assisted computational research · 30 December 2026**

The proposed bound is **A(19,6,5) ≤ 80**. A word of weight five is identified with a five-element set, called a block. Minimum Hamming distance six means no two distinct blocks share a triple. The task is to exclude a family of 81 blocks, since any larger family contains one of size 81. Attainability of 80, external review and scientific priority remain open.

## Reproduce

Extract the package, preserve file bytes and run from this directory. Use Linux with Bash, GNU coreutils, awk, Python 3.10+ and GNU g++ with C++17 and libstdc++. Keep assertions enabled and provide a writable, executable temporary directory. No network or external solver is needed.

| Command | Scope | Required final line |
| --- | --- | --- |
| `bash verify.sh` | Check hashes, rerun both partner searches on root types 213 and 274, verify all nine stored triangles and test five corrupted inputs | `A19 SAMPLE OK. Complete generation requires full mode.` |
| `JOBS=2 bash verify.sh full` | Regenerate the local catalogue and the partner searches for all 275 root types, compare counts and triangles, check the final certificates | `A19 FULL REPLAY OK` |

Require a successful exit as well as the final line. Full mode can take hours. The supplied scripts use timeouts for the compiled enumerators. Any interruption, timeout or mismatch leaves that check unresolved.

## Why these cases suffice

**Counting.** Each pair belongs to at most five blocks because their remaining triples must be disjoint on the other 17 points. A point of degree r satisfies 4r ≤ 18 · 5, so r ≤ 22. Call a point full if r = 22. With 81 blocks, the 405 point incidences exceed 19 · 21 by six. At least six points would have to be full.

**Local catalogue.** Delete a full point x from the blocks through it. The resulting 22 four-sets on 18 points cover no pair twice. Their degrees total 88, just two below 18 · 5. Among 21 uncovered pairs, at least eleven join two degree-five points. Fix one such pair. The two sets of five triples obtained from their blocks meet in a binary 5-by-5 grid with 14 or 15 occupied cells. The resulting nine grid types give 18,557 labelled completions. The local checker validates their explicit maps to [275 representatives](a19/reps.txt) and all 420 symmetry maps used in the search. Full mode regenerates the two largest intermediate files and checks [their recorded hashes](a19/rebuilt.sha256).

**Partner search.** Choose x with least catalogue index among the full points. At least 16 other points have pair degree five with x. Among the first 16, at least three must be full since at most two of the other points lie outside the selection. For each partner enumerate every complete link of equal or higher type that agrees with the fixed blocks. The five common triples admit all permutations and internal orders. The two unused points can also be exchanged. Reject a choice when it repeats a triple. Deduplicate identical links at the same partner.

**Final cases.** Join links at different partners when they agree on every common block and their union repeats no triple. A solution must produce a triangle. The recorded search has 73,739,085 distinct lists counted across root and partner choices, 417,460 compatible pairs and nine triangles. For each triangle, fix the four links and partition all remaining admissible blocks into groups of mutually conflicting choices. At most one block can come from each group. [The nine certificates](go19/certificates.json) give upper bounds of at most 71 in these cases. These nine cases depend on having at least six full points, so this last number is not an upper bound for unrestricted families.

## Scope of verification

The source and reference tables come from the 28 December 2026 working version. The original enumeration code is included. This edition adds a short sample, uses hashes for two regenerated files and includes the mathematical notes in German for [local coverage](a19/README.md) and [the partner search](go19/README.md).

The six-partner and sixteen-partner searches share code. Their first six positions are compared by the checker. The short test cannot detect all missing candidates. In particular, reviewers should examine completeness of the nine grids, the marked roles retained under symmetry and the early rejection of prohibited triples. The full search relies on implementation correctness. Only the final cases have separate conflict-class certificates.
