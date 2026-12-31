# No 70 words: the whole argument on one page

**Statement.** There are no 70 five-element subsets ("words") of an 18-element set such that any two share at most two points. For words of weight 5 this is the same as Hamming distance at least 6. With the 69 words of Aw, Chee and Ling (2003) this gives A(18,6,5) = 69.

The proof is a hand argument (sections 1–3) with two finite checks by program. Section 4 explains why the first check misses nothing. The argument fixes only two points.

## 1. What the words through one point look like

Fix a point x and remove it from the words that contain it. This leaves four-element **blocks** on the other 17 points, any two sharing at most one point. A point q lies in at most five of them, because the blocks through q use disjoint triples among the 16 remaining points.

Take any 20 such blocks. They have 80 = 17·5 − 5 incidences, so at most five points lie in fewer than five blocks, and **at least twelve points lie in exactly five**. Let q be one of the twelve. Its five blocks consist of q and five disjoint triples, and one point z is left over. Rename the points so that the triples are {0,1,2}, {3,4,5}, …, {12,13,14}, with z = 15 and q = 16. The other 15 blocks then form a family F with

> (∗) 15 four-element subsets of {0,…,15}, any two sharing at most one point, each sharing at most one point with every triple.

Renaming points inside a triple and permuting the triples keeps (∗). This group has 6⁵·120 = 933,120 elements.

**Check 1.** Up to this group there are exactly **82** families (∗), listed in `classes.txt` (one family per line, 15 numbers, bit i stands for point i). For none of them can a further four-element block be added to the 20 blocks.

**Consequence.** Every point lies in at most 20 words. If there were 21 words through x, any 20 of them would give one of the 82 families, and the 21st would be a further block.

## 2. Two full points that share five words

Suppose 70 words exist. They have 350 = 18·20 − 10 incidences. By step 1 no point exceeds 20, so at most ten points lie in fewer than 20 words and **at least eight points are full**, meaning they lie in exactly 20.

Let x be a full point. At least seven of the other 17 points are full. By step 1 at most five of those 17 share fewer than five words with x. Hence some full point y shares exactly five words with x.

Rename x = 17, y = 16 and the rest as in step 1. The words through x or y are then

- 5 words {16, 17} plus one of the five triples,
- 15 words {17} plus a block of a family F satisfying (∗),
- 15 words {16} plus a block of a family G satisfying (∗).

That makes 35. We may take F from the list of 82, since the renaming acts on x's side and G is kept completely general. A block of F and a block of G share at most two points. All other **35 words avoid x and y**. They are five-element subsets of {0,…,15} sharing at most two points with each of the 35 fixed words. Call all such subsets the **candidates** of the pair (F, G).

## 3. Thirty-five more words never fit

Two candidates that share three or more points exclude each other. If the candidates split into at most 34 groups whose members pairwise exclude each other, at most one word per group can be chosen, so at most 34.

For some pairs we use weights. Give some groups positive integer weights with sum B, and let every candidate lie in groups of total weight at least u, where u ≥ 1 is an integer. Then n chosen words pay at least n·u in total, while each group is paid at most once, so n·u ≤ B. If B < 35u, then 35 words are impossible. Plain groups are the case where all weights are 1 and B ≤ 34.

**Check 2.** For each of the 82 families F we list all labelled families G satisfying (∗) with |f ∩ g| ≤ 2 for all f in F and g in G. No symmetry of F is used to shorten this list. For every one of the **681,509** pairs a certificate of this form is verified.

So 35 further words never fit, and 70 words do not exist. ∎

## 4. Why check 1 misses no family

The checker does not trust the list. Count the pairs (F, p) where F satisfies (∗) and p ∈ {0,…,14} lies in four blocks of F.

- A block through a point p ≤ 14 avoids the other two points of p's triple. That leaves 13 points and so at most four blocks through p. Point 15 lies in at most five. F has 60 incidences, but degree at most three on 0–14 would allow only 15·3 + 5 = 50. So **every F has such a point p** and contributes to the count.
- *From the list:* a family with stabiliser of order s stands for 933,120/s labelled families. Summing 933,120/s times the number of its points p gives 552,290,400.
- *Without the list:* all points 0–14 are equivalent, so the count is 15 times the number of families where point 0 lies in four blocks. There are 24,624 choices of these four blocks, in three orbits of sizes 7,776, 1,296 and 15,552. An exhaustive search finds 664, 6,690 and 1,478 completions. Then 15·(7,776·664 + 1,296·6,690 + 15,552·1,478) = 552,290,400.

The listed families satisfy (∗) and are pairwise inequivalent. A missing family would make the first number smaller. The two are equal, so the list is complete.

## 5. What you have to trust

| Part | Covered by |
| --- | --- |
| Hand argument, including the counting idea of section 4 | Reading this page |
| Exhaustive enumeration of F and G | Rust checker (search over blocks with a colouring bound) and C++ generator (search point by point). The two programs use different search orders and agree on every list |
| No 21st block fits, the 82 families are inequivalent, symmetry orders, candidates of each pair | Rust checker |
| "This certificate excludes 35 further words" | Lean theorem `closed_sound` in `lean/GroupBound.lean`, axioms `propext`, `Classical.choice`, `Quot.sound` only |
| Evaluation of that check on all pairs | Rust checker. Separately, the Lean definition compiled to a program. That program reads the list of pairs exported by the Rust checker, so it is a second evaluation, not a second enumeration. It also relies on the Lean and C compilers and an unverified file reader |

Sections 1, 2 and 4 and the enumeration are **not** formalised in Lean.
