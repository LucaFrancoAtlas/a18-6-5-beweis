# A(27,8,6) ≤ 133 · Triple packings on 27 points

Luca Franco · ATLAS · AI-assisted research draft for review  
Original note dated 24 December 2026 · Review package prepared for GitHub on 30 December 2026

**Proposed upper bound.** The argument excludes a family of 134 six-element subsets of 27 points in which no triple occurs twice. It would also give A(28,8,7) ≤ 532 by counting point incidences. The exact maxima, external mathematical review and priority remain open.

Read the [two-page note](ATLAS-133-Short.pdf) or its [TeX source](ATLAS-133-Short.tex) first. It derives a contradiction from two finite statements about local families of five-sets. The Python checkers validate both local certificates. The mathematical reduction from the original packing problem still requires review. The [table of constant-weight codes](https://aeb.win.tue.nl/codes/Andw.html) is the comparison source cited in the note.

## Reproduction

Run in this directory with Python 3.10 or later, standard library only, without optimization.

```sh
python3 verify.py
```

This checks the two finite certificates, concrete positive controls, the counting arithmetic, the five test families, the two 96-record exports against the certified list, and every isomorphism permutation. The normal run uses the supplied exports and does not compile C. Each missing pair has both endpoints full throughout this discussion. At size 28 we classify **only** the systems having at least two such uncovered pairs.

The following run adds the C enumeration of all four 28-set cases, the data comparison at the level of every marked family, eight small direct-count checks, and the planted example.

```sh
python3 verify.py --cross
```

For that run plus the four long C searches at size 30, use Linux with GCC and glibc. Four jobs run one grid per process.

```sh
python3 verify.py --full --jobs 4
```

GCC 14.2.0 on Linux was used for the C reruns. The controls compare the original logs exactly. Their pseudo-random subsets depend on libc rand(). The actual searches of the four boards use no randomness. The planted control has no seed printed in the supplied report. Seed 7 reproduces its logged 3,195,009 nodes here. The five counting examples use one 130-block family from `minimal/core/q5.json` and four subsets, with Python seed 5. The separate C sources and logs are unchanged. The accompanying German report omits a reference to unrelated projects. The comparison program adds output only in a temporary instrumented copy of i2.c.

## What is checked

- [minimal](minimal/) includes graph certificates, Python checkers and positive controls from the earlier work. The German description of the reduction is [here](minimal/Reduktion.md). Its Lean scope refers to the larger research archive. No Lean compilation is required or claimed here.
- [A27_133_Gegenpruefung](A27_133_Gegenpruefung/) contains the supplied separate C implementation and logs. In i1.c every grid point can occur in at most four further matchings. After its row and column, only 17 partners are available, and every further occurrence uses four. At a selected cell the program chooses compatible incident matchings in increasing order and spends one unit per unfilled slot. The remaining candidates avoid closed cells. The sum of local excess demands over available matchings is a lower bound on unused slots. The budget of six at N=18 counts solutions of size at least 18. Zero solutions are reported at all four grids.
- The two C programs share common.h. They address different lemmas. They and the certificate route all use the same mathematical reduction. The unsuccessful SAT attempt in the supplied report contributes no evidence.
- [setcomparison](setcomparison/README.md) checks equality of the labelled marked records from the C search and the unfolded graph certificate. The 17 reduced leaves are counted with their explicit images. There are 96 marked records in total, with symmetric difference zero. After erasing the second mark there are 48 labelled systems.
- [unique](unique/) contains the 48 complete systems in lexicographic order and 48 explicit bijections. Each entry [i,p] in maps.json sends source point x in family i to p[x] in the corresponding target. All indices start at zero. The first family is the common source. This yields a single isomorphism class. Its ten full and sixteen degree-five points can be read directly from the representative. The file isomorphism.py is the optional map generator and writes maps.json. The entries in `sizes` are auxiliary search data. The verifier relies only on explicit bijections. The independent orbits.py calculation gives orbits of size 16 and 32 if the first pair is preserved as an unordered pair, and a single orbit if it can move.
- SHA256SUMS serves only for file integrity. The reduction and the correctness of the checkers are subject to review.
