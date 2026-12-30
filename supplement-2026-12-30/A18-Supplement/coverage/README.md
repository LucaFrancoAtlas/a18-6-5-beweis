# A short certificate for the transition to 65 starts

This replaces the subset loop in Section 6 of the verification note. It uses only the 23 specified links, the 65 starts and their masks. The checker reads no earlier permutations, search logs or generator output other than the certificate itself.

## Check the proof

In this directory run the following command using Python 3.10 or later. Replace `/path/to/data` with the directory containing the unpacked files `links.txt`, `roots` and `masks`. No additional packages are needed.

```sh
python3 -B check.py /path/to/data order.txt
```

A successful run ends with exit status zero and both lines below.

```text
PASS. 23 types, 11 ordered partners per type, 253 maps, 65 starts.
Every partner set of size at least 7 has a valid first hit.
```

## Lemma and proof

Fix one representative link on 17 points. Section 5 requires coverage of every set S of at least seven saturated partners. A permutation p from a start to the representative is usable whenever its partner y = p(16) lies in S and its transported mask B = p(M) avoids S. Point 17 is fixed.

Suppose we can list 11 maps with distinct partners y₁ through y₁₁, each with a transported mask contained in the set of its **earlier** partners. Only six points remain outside the list. Every S of size at least seven therefore meets the list. Choose the first partner in S. Its mask consists entirely of earlier partners, all outside S. The inverse permutation places the proposed packing in a permitted start. This proves coverage for every size from seven to seventeen.

For example, the first link has the ordered partners 3, 9, 11, 13, 4, 5, 7, 2, 15, 6, 16. The mask for partner 11 is {3, 9}. When 11 is the first partner in S, neither 3 nor 9 can lie in S.

Eleven maps per type are optimal for a list of individual permutations covering **all** such subsets. Ten maps can name at most ten partners. Seven of the other points would form an uncovered S. This argument concerns the specified coverage test. It does not assert that every candidate S is realizable by a packing.

## What the checker validates

Each certificate row gives a type, a branch and the 17 images p(0) through p(16). The five fixed blocks of the start link are formed by adjoining 16 to each consecutive triple on points 0 through 14. The other fifteen are the masks following the three initial fields on the corresponding line of `roots`. Each integer encodes a subset by its one bits, starting with point zero. The third label field in `roots` is historical.

The checker verifies bijectivity, exact equality of the entire transported link with the named representative, distinctness of the partners within each type, mask containment in the preceding partners, 11 maps per type and use of all 65 starts. These 253 rows suffice for 23 × 109,294 = 2,513,762 representative and subset pairs.

## Optional reconstruction and controls

```sh
python3 -B derive.py /path/to/data regenerated.txt
cmp order.txt regenerated.txt
python3 -B controls.py /path/to/data order.txt
```

The generator builds bipartite point versus block incidence graphs. It refines colors simultaneously in the two graphs, branching over all candidate images in a tied color class. A bijection preserving incidences must preserve every refinement and must follow one branch. Every resulting point permutation is checked directly on all blocks. The inputs yield 6,350 permutations and 279 distinct conditions when grouped by start, partner and transported mask.

To construct an order, begin with an empty list and append any new partner whose mask lies entirely in the list. Stop when no further partner qualifies. Every missed set is disjoint from the list by induction. Conversely the complement of the final list is itself missed, since every partner outside the list has a mask meeting that complement for each available map. Hence the complement is the largest missed set. Here its size is at most six for each type. The first 11 entries suffice.

The optional controls reject a deleted row, a repeated partner, a bijection with the wrong link image, a non-bijection and an invalid mask. They also enumerate every candidate set with all regenerated conditions. Removing any one of the 65 starts leaves at least one set uncovered by the remaining starts. Removing start 1-1 leaves 86,475 uncovered sets. These counts apply to the supplied starts and masks. Other choices of starts or masks may behave differently. See [the reconstruction log](derive.log) and [the deletion counts](controls.log).

## Scope

The argument assumes the classification of the 23 link types and the existence of at least seven other saturated points, as established in earlier sections of the proposal. It verifies the transition to the starts. The global continuation searches in Sections 7–9 require separate justification.
