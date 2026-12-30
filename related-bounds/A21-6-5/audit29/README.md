# Independent audit of the two degree-29 centres

This directory checks the grid reduction, the transport of queries and the last local obstruction for the profile with two degrees 29 and nineteen degrees 28. It assumes the classifications in base/near21 and base/links28, including the automorphism orders in the latter. The two centres x and y have pair degree six. Each has four partners of pair degree five and sixteen of pair degree six. All pairs have degree at least four. These hypotheses come from earlier reductions.

## Counting the database without generating its images

Let z be the unique point omitted by the six disjoint triples through x and y. In its link of 28 quadruples, x and y never occur in a common quadruple. The quadruples through x give a disjoint family of a triples on the other 18 points. Those through y give b such triples. Each of a and b is five or six. Exchange the two roles when necessary so that a ≥ b. If the sizes are equal both orders must be counted. The row and column intersection numbers are zero or one, since a repeated pair in the link is impossible. The other cells, including the points in neither family, are determined by the row and column margins and the total of 18 points.

mass.cpp decodes the grid identifiers from residual/make.txt. It generates every permutation of the columns and sorts the row patterns. No two reported grids generate the same pattern. All relevant ordered pairs in every representative of the 28-quadruple catalogue are assigned to a grid by this independent lookup. The catalogue scan skips links of minimum degree below four. The computation finds 168 nonempty grids and 2,959,394 ordered occurrences.

For each grid G let H be its point permutation group preserving each of its two triple families separately. For each column permutation giving the original sorted row patterns, the number of admissible row permutations is the product of the factorials of row multiplicities. Multiply their sum by the product of factorials of all cell sizes, including the cells outside one or both families. This gives the order of H without constructing its permutations on points.

For each representative L, let n(L,G) count its ordered occurrences with this grid. The number of distinct labelled completions on the specified grid is

\[
 |H|\sum_L \frac{n(L,G)}{|\operatorname{Aut}(L)|}.
\]

Indeed each occurrence admits exactly |H| identifications with the specified ordered grid, the two selected points mapping to the prescribed roles. Every labelled completion counted this way has exactly one source isomorphism class. Its preimages are exactly the isomorphisms from that representative to the labelled completion, numbering |Aut(L)|. This accounts both for changes of the two selected points and for stabilizers fixing those points.

All 168 predicted counts agree exactly with make.txt using common denominator 96. The 140 grids of size 5 by 5 give 6,163,863 lists. The 21 grids of size 6 by 5 give 3,437,579 lists. The seven grids of size 6 by 6 give 5,780,058 lists. In full mode the program checks all 15,381,500 binary lists for strict ordering, padding, correct length, admissible point degrees and pair disjointness with the grid and within the list. These checks and the count prove equality with the required database under the catalogue assumptions.

## Transport between the two representations

routecheck.cpp checks the 1,040 roles of the second centre in the 65 allowed first links. It tests all 6,323,070 source records for validity, strict ordering within each role and agreement with the reported counts. For each transported record, it reconstructs the point permutation without using the grid canonicalizer. The first 23 or 24 projected rows come from the first centre and omit z. For each of the 18 points the set of row indices containing it is a signature. The signatures are distinct, which the program also checks directly. Matching the two sets of signatures determines the bijection. The program checks every remaining projected block and both triple families after this bijection, exchanging the families exactly when a size-five family comes first and a size-six family comes second. Each source record occurs exactly once.

coverage.py checks that the scan summary uses every one of the 1,008 query files exactly once, in individual jobs or complete groups of six. It compares scan sizes, positive queries, accepted rows, and per-type closure counts with the other tables. There are 4,073 nonempty queries and 123,026 accepted rows.

## Local upper bound on the final records

corecheck.cpp checks all 123,026 records in cores.bin directly. It validates the fixed blocks and the three centre degrees. Once these centres are removed, the 8,568 potential further blocks on 18 points are tested against the projections of the fixed blocks by a table of direct intersection counts. For each record choose a remaining point minimizing the number of available blocks through it plus four times its current degree. Make two candidates adjacent precisely when they intersect in at most two points. The maximum clique gives the exact maximum number of locally compatible additions through that point.

The recursion colours the available vertices greedily by independent sets. It considers the last vertex of the current colour prefix, first with its remaining neighbours and then by omission. Each colour can contribute at most one vertex. A prefix that cannot improve the greatest size already reached need not be explored.

The first selected point suffices for every record. Its existing degree plus its exact maximum number of additions is at most 26 in all cases. The histogram in order from 21 to 26 is 90, 11,979, 71,935, 33,426, 5,368 and 228. The required degree of 28 is impossible.

## Scope and reproduction

The audit relies on the original search arguments for generating the initial pair lists and for finding all compatible rows in the database scan. It does not independently repeat those two exhaustive searches. The mass argument, the transport checks and the final bound use separate code throughout.

Run with GNU g++ supporting C++17, GNU coreutils, Bash, Python 3 and active assertions. Place audit29 next to base and residual. BASE and RESIDUAL may override their locations.

* `bash run.sh` uses the catalogues and the text summaries in residual.
* `bash run.sh full` additionally requires the generated files db/*, r5 through r70 except r29, bucket/* and cores.bin. Run after the original residual calculation, while these intermediate files are available.

A successful run ends with OK and exit status zero.
