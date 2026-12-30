# Audit of one degree-30 point and twenty degree-28 points

This audit addresses this degree sequence on 21 points only. Its sum of degrees is 590, so it would give 118 blocks. The other degree sequences require separate arguments.

| Root type | Fixed pair | Group size fixing both points | Equal keys, counted with multiplicity | Pairs checked and excluded |
|---:|:---:|---:|---:|---:|
| 0 | 8, 18 | 4 | 34,054,194 | 88,473 |
| 1 | 0, 10 | 3 | 41,612,802 | 4,503 |
| 2 | 8, 18 | 4 | 33,955,589 | 15,230 |
| 3 | 8, 18 | 36 | 29,357,115 | 7,054 |
| 4 | 0, 10 | 36 | 8,663,718 | 27,752 |
| **Total** | | | **147,643,418** | **143,012** |

## Coverage and symmetry

Write \(x=20\) for the degree-30 point. Every pair through it has degree six, so its link is a 4-GDD of type \(2^{10}\). In each of the five templates we may specify **one** missing pair \(y,z\) in advance. Both points must have degree 28. No transitivity on missing pairs is needed.

The check in `coverage.py` reads all 91,167 local templates and verifies each as a packing. The 15 discarded templates are exactly those with a degree-three point. Each has only one such point. If a pair has degree three, both endpoint links belong to these 15. The separate `three21` comparison of these endpoints at all positions under the five full roots has 1,864 matching keys and zero compatible pairs. This justifies retaining 91,152 templates. Discarding the 15 would require this extra argument even if the chosen pair itself had degree six.

For a link at \(y\), each of the 1,109,725 possible roles of \(x\) gives six disjoint triples and one unused point. The unused point must map to \(z\). The six triples map bijectively to the prescribed triples, with arbitrary internal order. Each remaining quadruple intersects each triple at most once. Thus all its three-subsets can be tested when their last point is assigned. A triple in a shared block cannot be duplicated within a valid partner link. Only blocks of the root outside the shared list require additional tests. When the partner is \(z\), the unused point maps to \(y\) and is again deleted in the stored projection.

The audit checks the 60 catalogue intervals and their role counts. It verifies all point permutations on the original blocks and checks group closure. Picking a least first image, then a least second under the stabilizer of the first, then a least third under the stabilizer of the first two preserves each orbit. On each side the retained prefixes and their images cover all \(36\cdot30\cdot24=25,920\) ordered prefixes.

The key is the entire family of triples in the blocks containing both partners. Simultaneous relabelling can minimize this key. It is essential to retain **every list** over the least key, including ties. The generator expands every prefix representative by all group elements giving the least key. For four roots an automorphism exchanges the two partners. The audit verifies that this switch normalizes the group. Therefore different choices of a map back to the least key differ by an element of its stabilizer, and the complete family of lists is preserved. Type 1 uses separate runs for both sides.

## Independent comparison and closing test

`rejoin.cpp` uses the 60 generated batches. It checks closure under the stabilizer of each key and deliberately uses the last available map to break a tie in switching sides. It compares all quadruples from opposite lists directly by intersection size. Blocks shared by both lists agree by their common key. All resulting pairs match the saved records exactly after sorting.

`residual.cpp` reads the five original links from `full21/links.txt`. It decodes the saved lists into blocks on the original 21 points, checks every pair of fixed blocks, verifies all three centre degrees and rejects duplicate records. For pair degree \(d\) the fixed family has \(74-d\) blocks. All new blocks must avoid the three centres. Of the \(\binom{18}{5}\) five-subsets, 1,926 survive the root alone. Direct intersections with the other fixed blocks leave 29,054,868 candidate occurrences across all records.

For a remaining point \(p\) with current degree \(r\), partition its candidates into classes of mutually conflicting blocks by first fit. Two blocks conflict if they share at least three points. Fewer than \(28-r\) classes suffice to rule out the record. The test tries numeric and lexicographic block orders and order by number of conflicts, each in both directions. The choice of order only affects the quality of the bound. This closes all 143,012 rows, including the seven exceptional records, without branching. The final two columns of `residual.txt` give the maximum numbers of points and orders tried in a row.

## Replay and limits

Use Python 3.10+, GNU C++17 and active assertions on little-endian Linux. Pass paths relative to this folder or absolute paths.

```sh
bash run.sh ../engine ../base
bash run.sh ../engine ../base join
```

The second command additionally requires the 60 raw binary batches under `engine/batch`. The two independent C++ checks share no source with the original generator or closing program. The audit used the supplied local catalogues and generated batches. It did not repeat the construction of the 91,167 templates or regenerate all partner lists. These remain dependencies for a complete reproduction. The degree-three comparison reuses the original `three21/three.cpp`.
