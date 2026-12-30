# 91 inequivalent families of 71 blocks on 19 points

Luca Franco · Extract from a 28 December 2026 working package, assembled 30 December 2026 with AI assistance.

Each family consists of 71 distinct five-subsets of {0, …, 18}. No triple repeats. One point occurs 22 times and two other points occur 21 times each. These latter two points occur together exactly twice. No assumption is imposed on the remaining degrees.

This is an existence result **under those conditions**. The unrestricted problem is A(19,6,5). Nothing here establishes a maximum, exhaustiveness of the list, a new unrestricted lower bound, or priority.

## Verify the examples

Run from the extracted directory with Python 3.10+ and assertions enabled.

```sh
python3 -B examples.py
```

The [CSV file](base/two19/examples.csv) lists the family number (0–90), block number (1–71), and five point labels. The verifier checks the intersections and degree conditions. Starting with point degrees, it refines each label twice using the sorted multiset of pair counts and neighbouring labels. Relabelling the points preserves the sorted final labels. The 91 distinct results therefore establish pairwise inequivalence. The verifier also tests three malformed inputs.

The CSV and Python verifier were extracted without changing their bytes from the working archive with SHA-256 `b42ff681449d8c8f285c449787624edf7e76cb17ee4057e48daef4f8ff211a8e`. The archive date records the working version, not a public posting.
