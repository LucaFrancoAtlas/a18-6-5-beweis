# A(18,6,5) · Choosing the first two centres

Luca Franco · AI-assisted research materials for review

This supplement concerns [the proposed exclusion of 70 words](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1). A full point belongs to 20 blocks. A putative 70-word packing has at least eight full points. The question here is which start cases must be considered when choosing the first two full points.

## Two statements to check separately

1. **Ordered coverage.** For each of 23 possible first links, 11 ordered maps cover all sets of seven or more other full points. A map's exclusion mask contains only earlier partners. The first partner in the set therefore has a mask disjoint from it. The [coverage proof and verifier](coverage/README.md) use 253 maps and all 65 starts. Eleven maps per type are optimal for this specific requirement to cover every such subset.
2. **Choice of the first point.** For a full point x, let K(x) count positions y with positive deficit 5 − λ(x,y), where λ counts the blocks containing both points. The [additional lemma](starts/K221.md) shows that we may choose a full point maximizing K with either K ≥ 4 or deficits 2, 2, 1. Its local part uses [pairs.cpp](starts/pairs.cpp) and [table.py](starts/table.py). Five types disappear as choices of the **first** centre only. The older 65-start computation does not need this lemma.

Combining the two statements retains 18 whole types. No order within a retained type changes, so no dependency on an earlier partner is lost. Restricting the ordered certificate to those types gives 198 maps and 56 starts. This restriction is a direct consequence of the two checks. It does not assert that 56 starts are minimal.

## Reproduction

Run in this directory with Python 3.10 or later, without optimization.

```sh
python3 -B check.py
```

The script verifies the file manifest, all ordered maps, the conditional restriction to 56 starts, and the sums from stored search tables. It also recomputes the two local R1 counts. For the omitted-pair graph the 5-cycle has 95 candidate blocks and 430 compatible nine-block families. The triangle with a double edge has 96 and 944 respectively. Neither permits ten. This assignment follows the table in [K221.md](starts/K221.md). It clarifies the order of the two cases in the December 16 report.

The recorded third-centre counts are 208,817,218 before the additional masks, 151,013,366 with masks, and 108,600,000 on the 56 retained starts with masks. These count local options before the third-centre K test. They are not counts of distinct codes.

For the finite checks used in the extra lemma, the local classification, and controls, use Linux with GNU g++ supporting C++17 and libstdc++.

```sh
python3 -B starts/verify.py
```

For the much longer recomputation of both stored search variants on **all 65** starts, use the following command and require successful exit and the final RECOMPUTED 65/65 message.

```sh
python3 -B starts/verify.py --full --both --jobs 4
```

The short checks cannot certify the outcome of the full search. The variants share reductions and code. External review of the proposed bound remains open.

## File provenance

- The files in `starts/` are verbatim from the 28 December 2026 working archive `ATLAS-70-Pruefpaket.zip` (SHA-256 `f890599e825f0b9b053e25051315749da05077fb84ede7396b98d33a6b106efe`). Proof notes in this folder are in German.
- The files in `coverage/` come from `addendum/transition/` and three input files from the base archive in the 28 December review package `ATLAS-69-Review.zip` (SHA-256 `a2dce767c9556ddb0c5fff3d03e6b4e37c0aefe0d6bfbe7661b22ea882f97a47`). The roots and masks in both folders match byte for byte.
- This index, the top-level scripts, the restricted count of 198 maps, and the outer manifest were prepared on 30 December 2026. Working dates identify versions. They make no claim of public disclosure on those dates or of scientific priority.
