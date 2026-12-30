# Proposed upper bound A(21,6,5) ≤ 117

Computational argument for review · 28 December 2026

## 1. Definitions and elementary reductions

Let \(A(n,6,5)\) be the largest size of a binary length-n code of weight five and minimum distance at least six. A word is its five-element support. Two distinct supports have distance ten minus twice their intersection size. Thus a code is a family of five-sets, called blocks, with no repeated triple. Write M for its size, r(x) for the number of blocks through x and λ(x,y) for the number through both x,y. Then

\[
\sum_x r(x)=5M,\qquad \sum_{y\ne x}\lambda(x,y)=4r(x),\qquad
\lambda(x,y)\le\lfloor(n-2)/3\rfloor.
\]

The last inequality follows by removing the two points from their common blocks. The remaining triples are disjoint. The link at x consists of the quadruples obtained by removing x from its blocks. No pair can occur twice in this link.

It suffices to exclude exactly 118 blocks on 21 points. A larger family could be reduced to the relevant size by deleting blocks. In the rest of this argument, a list at a centre means **all** blocks through it. Once such lists are fixed, added blocks avoid all these centres. Discard all candidates containing any used triple. For any remaining point v of current degree d, partition candidates through v into c classes, each consisting of pairwise incompatible blocks. Then r(v) ≤ d+c. Alternatively use the exact clique number in the graph joining compatible candidates. Different points may be bounded independently because each bound applies to every completion.

## 2. Finite enumerations used below

A template is a representative up to point permutation. The local searches give the following counts.

| Points in the link | Quadruples | Templates | Location |
|---:|---:|---:|---|
|20|30|5|base/full21|
|20|29|66|base/near21|
|20|28|91,167|base/links28|

The first 5 types on 20 points in base/pair/pool21 have degree 30, the next 66 degree 29, indexed 5 through 70. This ordering is used throughout. The five full types are the known designs of Kreher, Ling, Rees and Lam. The program base/full21/source.py develops their Table 1. Fix a point and its unique missing partner. Their triples partition the remaining 18 points in two ways and yield one of seven cubic bipartite grids. The program enumerate.cpp searches the unused pairs for the 18 further quadruples, and classify.py compares the full sets of labelled completions against those obtained by relabelling the five designs. The 29-block case is described in [base/near21](base/near21/README.md).

Here is the key coverage argument for the largest 20-point catalogue. In a link of size 28 the total shortfall of local degrees from six is eight. At least twelve points have degree six, each with a unique partner missing from its quadruples. If two such points are missing partners of one another, fixing them yields two partitions into six triples on the other 18 points. Their intersection matrix is binary, with each margin three. Enumeration up to row and column permutations gives seven forms. Otherwise at least two of the twelve have the same missing partner h among at most eight deficient points. These two lie together in a quadruple. Their other five triples on either side partition the same 15 points. The resulting cubic five-by-five matrix has a 2-regular complement with cycles of lengths ten or four and six. This gives two forms.

The remaining quadruples are edge-disjoint four-cliques in the graph of still usable pairs. When picking a point, its cliques correspond to disjoint triangles in its neighbourhood. For k cliques still required, the sum of the floors of the remaining vertex degrees divided by three must be at least 4k. Branching also allows unused neighbours. The two cases give 73,982 and 17,185 types respectively. The exact restrictions on h, capacity tests and symmetry steps are in [base/links28](base/links28/README.md). In particular all degrees from zero to five for h are covered.

For aligning a second list with the first at pair degree d, try each admissible local role of the first centre, then map the d common triples and the unused positions in every permitted way. Before symmetry, this gives \(d!6^d(n-2-3d)!\) maps per role. Any quadruple outside the common list meets each of those triples at most once. Thus a forbidden triple can be checked as soon as its final point is assigned. A violation cannot be repaired by assigning later points. Identical sorted full lists can be merged. Additional symmetry reductions must preserve the joint data and are discussed separately.

## 3. Reduction of 118 blocks on 21 points

Call a point high if r ≥ 29. We have r ≤ 30, λ ≤ 6 and 5M=590. Three high points would yield an edge for two partners with a least-type high root, allowing all 20 positions. The enumeration [base/all21](base/all21/README.md) gives 7,840 edges for degree-30 roots and 2,907 for degree-29 roots. The largest sums of local upper bounds are 527 and 531. Both are below 590. Hence there are at most two high points.

With at most two, and 21·28=588, the only options are a single 30, two 30s, a 30 with a 29, or two 29s. For high points x,y let s=r(x)+r(y)+19·28−590. At most s of the other points can have degree below 28. Finding s+1 distinct shortfalls excludes that pair. The [pair search](base/pair/README.md) uses this test, then checks the two exceptional 21-point cases by fixing an additional complete list.

| High degrees | Pair degree | s | Representatives excluded |
|:---|:---|---:|---:|
|30,30|6|2|220|
|30,29|6|1|44,800|
|29,29|4 or 5|0|175,828|

A degree-30 point has all local degrees six. For degree 29, catalogue inspection gives minimum four. In the two-29 case of pair degree six, the sole type with a degree-four partner, index 29, is excluded at either endpoint by [base/high21](base/high21/README.md) using 51,731 representatives, without imposing type order on its partner. This leaves 65 possible types for either endpoint.

Thus the two degree profiles still to exclude are (30,28 repeated 20 times) and (29,29,28 repeated 19 times). Every degree-28 link has minimum local degree at least three. Just 15 of its templates have a degree-three point, each with exactly one such point. If λ(y,z)=3 then both endpoints have these templates. Fixing a high point and comparing the lists of both endpoints in [base/three21](base/three21/README.md) produces 53,204 matching keys and no compatible pair. We may therefore use precisely the remaining 91,152 templates as the allowed catalogue for degree 28.

## 4. One degree-30 point

Call it x. The 30 quadruples cover 180 of the 190 pairs on the other points. Each point has a unique missing partner. Choose just one such pair y,z in each of the five templates. Any hypothetical solution supplies both degree-28 lists for this particular choice. No transitivity assumption is necessary. For each of the 1,109,725 degree-six roles of x in eligible templates at y, the six triple images are prescribed up to ordering and internal permutations, and the sole unused point must map to z. Apply the same reasoning at z.

The group G of the root fixing y and z acts on ordered images of these triples. For the five cases its orders are 4, 3, 4, 36 and 36. A nonidentity element fixes at most two of the other points, so the first ordered triple has trivial stabilizer. The prefix test in engine/gen.cpp retains an image in every orbit. As a check the number of first extensions times the group order is exactly 36 times the number of starting roles in all 60 intervals.

Key each extension by the entire common list at y,z. These common blocks avoid x. Store the smallest key under G, retaining **every** image giving it. For a solution there is one simultaneous group element minimizing its common key, hence the two corresponding list images are both retained. For four templates a verified symmetry exchanges y,z. It normalizes G, so after using that symmetry, any two maps back to the least key differ by an element fixing the key. All resulting choices are available by closure of the list over that key. For type 1 generate the other side separately.

It remains to test exclusive blocks from opposite lists for a common triple. The main test intersects sets of triples. The second test compares individual blocks. The latter also checks closure over the keys and uses a different tie-breaking convention.

| Type | y,z | Equal-key comparisons | Compatible pairs |
|---:|:---:|---:|---:|
|0|8,18|34,054,194|88,473|
|1|0,10|41,612,802|4,503|
|2|8,18|33,955,589|15,230|
|3|8,18|29,357,115|7,054|
|4|0,10|8,663,718|27,752|
|Total| |147,643,418|143,012|

Each retained case fixes 74−λ(y,z) blocks. The first calculation uses local partitions for 143,005 cases and branches on the inclusion of individual candidates for seven. The [direct second calculation](audit30/README.md) on the original blocks uses several greedy orders and finds a point with upper bound below 28 in every case, including those seven.

## 5. Two degree-29 points

Let them be x,y, with x of smaller or equal template index. Their six common blocks use **exactly 18 of the 19 other points**. Call the missing point z. The lists at x,y contain 52 distinct blocks altogether. Each possible role of y with degree six in the first list is tried. For the second list take every type of index at least the first among the 65 allowed types and every degree-six role of x. Match the unused points, permute the six triples and their members, and reject repeated triples as in Section 2. Equal full lists are merged within a role. There are 65·16=1,040 roles and 6,323,070 resulting queries. Counts before and after merging agree at every position with the earlier all21 computation after independently subtracting occurrences of partner type 29 where relevant.

In the link of z the points x,y never occur together. Their lists there prescribe two families of disjoint triples on 18 points. Each family has size five or six by Section 4. Each triple from the first family intersects a triple from the other in at most one point. Order the two families by decreasing size, preserving their order on ties. The binary intersection matrix determines them up to relabelling. The margins prescribe the points belonging to just one triple, and subtraction from 18 gives the number in neither family. Row permutations and sorted columns give a canonical matrix.

Consider all ordered roles of x,y satisfying these constraints in the 91,152 templates at z, with both orders included on ties. For each of the 2,959,394 occurrences, take one identification with the standard matrix and then every permutation preserving its two triple families separately. This includes permutations within cells outside the covered rows or columns. Sort and deduplicate the remaining 28−a−b quadruples as lists, where a,b are the two family sizes. The database has 168 shapes and 15,381,500 lists.

An independent count for shape G uses its point permutation group H preserving the two families. If n(L,G) is the number of ordered roles of the given shape in template L, the expected number of distinct labelled lists is

\[
 |H|\sum_L n(L,G)/|\operatorname{Aut}(L)|.
\]

Each ordered occurrence has exactly |H| identifications. Conversely, for a given labelled completion the source representative is unique and the identifications producing it are exactly the isomorphisms from that representative. The [second calculation](audit29/README.md) computes the group orders from row and column multiplicities and cell factorials. It matches every shape and validates every binary list. For each query a single identification suffices because every compatible orientation of the completion is in the database.

Only the 52−a−b fixed blocks avoiding z can cause new conflicts. After deleting x,y they are triples or quadruples. A remaining quadruple of the link of z is forbidden exactly when it contains a triple of one of these projections. The generator skips impossible prefixes of sorted lists. An [independent reverse scan](audit_scan/README.md) instead intersects query bit vectors for every list. The implicit product over equal shapes contains 1,284,812,640,217 pairs. The two procedures return identical hits with multiplicities.

| a,b | Shapes | Queries | Queries with hits | Complete three-centre families |
|:---:|---:|---:|---:|---:|
|6,6|7|1,611,435|3,106|112,992|
|6,5|21|3,230,257|875|9,796|
|5,5|140|1,481,378|92|238|
|Total|168|6,323,070|4,073|123,026|

To check the relabelling, the ordered incidence patterns in the projected blocks of the first centre distinguish all 18 points in each query. The permutation can thus be reconstructed without the canonicalization code. The [inverse check](audit_restore/README.md) compares every output with its original 52 blocks and its exact z completion.

The last step returns to the 21 original points. All 18 other points require degree 28. Local partitions exclude 123,020 families. For the remaining six a partition plus inclusion or exclusion bounds a point by 27. The separate search in audit29/corecheck.cpp enumerates all admissible additions through one chosen point per family, computing a maximum clique by branching with proper colouring bounds. The choice minimizes candidate count plus four times current degree. The score is used only to select a point. The largest resulting upper bound is **26**. Thus every family is excluded.

Sections 4–6 cover both profiles and exclude 118. The proposed bound is \(A(21,6,5)\le117\).

## 6. Immediate consequences

At weight w, the sum of the numbers of words through individual coordinates is w times the size. Deleting a fixed coordinate from all words containing it preserves the distances. Thus

\[
 A(n,6,w)\le\left\lfloor\frac{n}{w}A(n-1,6,w-1)\right\rfloor.
\]

Apply the floor at each step. These four consequences are conditional on the proposed bound.

| Starting point | w=6 | w=7 | w=8 | w=9 |
|---|---:|---:|---:|---:|
|21 points, 117|A(22,6,6) ≤ 429|A(23,6,7) ≤ 1409|A(24,6,8) ≤ 4227|A(25,6,9) ≤ 11741|


## References

* A. E. Brouwer, [Bounds on constant weight codes](https://aeb.win.tue.nl/codes/Andw.html), and [Agrell’s table](https://codes.se/bounds/cw.html), for comparison.
* D. L. Kreher, A. C. H. Ling, R. S. Rees and C. W. H. Lam, [A note on {4}-GDDs of type 2¹⁰](https://pages.mtu.edu/~kreher/ABOUTME/preprints/GDD.pdf), Table 1.

This is a finite computational argument. The principal review dependencies are completeness of template generation, the partner alignment searches and the coverage of all symmetry reductions. Tests of saved examples and the two final closing procedures alone do not settle these issues.
