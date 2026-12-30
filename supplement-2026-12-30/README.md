# A(18,6,5) · Supplement of 30 December 2026

Luca Franco · AI-assisted computational research · Open for review

Can 70 five-element blocks on 18 points avoid repeating any triple? A complete exclusion would establish the proposed maximum of 69. The [report of 16 December](../2026-12-16-A18-6-5/A18_6_5_Bericht.md) and [checks of 22 December](../audit-2026-12-21/CHECKS.md) remain available.

| Question | Evidence | Scope |
| --- | --- | --- |
| Why do 65 starts suffice? | [Ordered coverage proof](A18-Supplement/coverage/README.md) and [253 maps](A18-Supplement/coverage/order.txt) | Verifies the choice of partner including the masks, given the 23 first-link types. |
| Why can nine starts be omitted? | [First-centre lemma](A18-Supplement/starts/K221.md) and [finite check](A18-Supplement/starts/pairs.cpp) | Only the first centre is restricted. The 56 retained starts use 198 ordered maps. The full runs kept all 65 starts. |
| Does the second-link enumeration contain the right objects? | [Ten-page note, Appendix D](ATLAS-69-Review.pdf) and the image comparison in the review ZIP | Compares 559,659 second links individually within their starts, including duplicate detection. |
| Can the last step be computed another way? | [Appendix F](ATLAS-69-Review.pdf) and the binary search in the review ZIP | All 325,956,686 recorded terminal calls rejected the target. Earlier selection steps are shared. |

The ordering restriction and the additional first-centre lemma reduce the recorded third-centre options from 208,817,218 to 151,013,366 and then to 108,600,000. These are counts at one search stage, before its K filter.

## Reproduce

- [Small ZIP](A18-Supplement.zip) · [Browse its sources and instructions](A18-Supplement/). Extract the ZIP, enter `A18-Supplement` and run `python3 -B check.py` with Python 3.10 or later. Run `python3 -B starts/verify.py` on Linux with GNU g++ to include the finite checks behind the first-centre lemma.
- [Review ZIP](ATLAS-69-Review.zip) · Extract in a separate directory. Run `python3 -B recheck.py` there for the local certificate, stored totals, formulas and examples. Use `python3 -B recheck.py --images` to compare the second links or `python3 -B recheck.py --full --jobs 4` for the supplemental search. See its README for prerequisites and the separate C and C++ runs.
- [SHA-256 digests](SHA256SUMS) · The PDF is the same file as in the review ZIP. That archive is the 28 December working version. The small ZIP assembles material from that date with a verifier and combined counts prepared on 30 December.

## R1 and review status

The case order in the original narrative needs clarification. In the omitted-pair graph, the 5-cycle has **95 candidates and 430 compatible nine-block families**. The triangle with a double edge has **96 and 944**. Neither admits a ten-block family. See the [working table](A18-Supplement/starts/K221.md) and [direct recount](A18-Supplement/r1_counts.py).

[Issue 1](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1) contains an external report of a separate implementation and checks of the reduction. A separately checkable certificate for the entire exhaustive search remains open. These materials make no claim of peer review, priority or official table acceptance.
