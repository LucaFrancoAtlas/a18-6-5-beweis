# Related constant-weight code bounds

Luca Franco · 30 December 2026 · AI-assisted computational research

Each proposed upper bound is open for independent review. The packages address three different parameters. None establishes that its upper bound can be attained.

| Proposed bound | Family to exclude | Evidence and instructions | Download |
| --- | --- | --- | --- |
| [A(19,6,5) ≤ 80](A19-6-5/) | 81 five-sets | [275 local types](A19-6-5/a19/README.md), partner search and [nine final certificates](A19-6-5/go19/certificates.json) | [ZIP](A19-6-5.zip) |
| [A(21,6,5) ≤ 117](A21-6-5/) | 118 five-sets | [Reduction, local catalogues and two final branches](A21-6-5/PROOF.md) | [ZIP](A21-6-5.zip) |
| [A(27,8,6) ≤ 133](A27-8-6/) | 134 six-sets | [Two-page argument](A27-8-6/ATLAS-133-Short.pdf), local certificates and [comparison with a C enumeration](A27-8-6/setcomparison/README.md) | [ZIP](A27-8-6.zip) |

In each row, no triple can occur in two different sets. Excluding the stated family also excludes every larger one, since a larger family contains a subfamily of the stated size.

## Examples on 19 points

The [91 pairwise inequivalent families](A19-Examples/) each contain 71 five-sets. One point occurs 22 times and two others occur 21 times each. These latter two occur together twice. The CSV and verifier are available as a [separate ZIP](A19-Examples.zip). The examples establish existence under those conditions. They do not determine the maximum or exhaust all such families.

## Verification

Each folder has its own instructions. Run the checks from the extracted directory. The short checks passed during packaging. They cover selected cases or verify stored evidence. The much longer searches have not all been repeated end to end for this release. Review of the reductions and completeness of the enumerations is still needed.

[SHA256SUMS](SHA256SUMS) lists the four ZIP downloads. With all four files and that list in one directory, run `sha256sum -c SHA256SUMS` to check the downloads.

[Main study on 18 points](../README.md) · [Supplement for 18 points](../supplement-2026-12-30/)
