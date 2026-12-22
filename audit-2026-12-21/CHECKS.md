# Reproduce the 70 and 71 checks

**22 December 2026 · AI-assisted research by Luca Franco.** The exact value of A(18,6,5) remains a research claim in this repository. A 70-word witness would refute the proposed value 69. A 72-word witness would also refute the proposed upper bound 71.

## Start with the mathematics

[Brouwer's distance-six table](https://aeb.win.tue.nl/codes/Andw.html) lists 69–72 for length 18 and weight 5, and 20 for length 17 and weight 4 (checked 22 December 2026). [Aw, Chee and Ling, Theorem 1](https://ymchee66.github.io/home/PDF/6cwc.pdf) supplies the known lower bound. [Lean checks three witnesses](Hamming69.lean).

Fix a coordinate. Keep only the words using it, then delete it. Their weight drops to four and their distances stay unchanged. Thus the length-17 bound caps each coordinate at 20 occurrences. Counting incidences gives 5m ≤ 360. At m = 72 equality forces all 18 coordinates to occur 20 times. At m = 70 at least eight do.

[LinkBound70.lean](LinkBound70.lean) checks this argument with the length-17 bound as an explicit hypothesis (`Bound17`). Inspect `shorten`, `johnson72`, `allSaturated72` and `selectFrom17`. The hypotheses of `upper71` and `upper69` identify the missing global exclusions. Neither theorem imports a solver verdict as an axiom.

## Recheck the proposed upper bound 71

Use Python 3.11+ with assertions enabled. Run all commands from this directory in a fresh checkout. Save the [pinned repository snapshot](https://codeload.github.com/LucaFrancoAtlas/a18-6-5-beweis/zip/3595d7bff5d10db0b4d6b1e6b57742c0c64737db) as `source71.zip`.

```sh
python orbit_audit71.py
python core_cover71.py
python cover71.py 3
python -c "import json; assert json.load(open('cover71.json')) == json.load(open('expected71.json'))"
```

[The exact-cover search](cover71.py) works directly on the 90 remaining pairs for each representative. Each admissible four-set covers six pairs. The search picks a remaining pair and tries every compatible four-set containing it, discarding overlaps. Any completion must choose one of those alternatives. An empty set of remaining pairs is a witness. The script stops on one.

**Local result:** 23 types, 39,176 representatives, 2,175,106 search nodes, zero completions. [Per-type counts and trace digests](expected71.json) record the node count sequence, not proofs. This second implementation avoids CNF and LRAT, but shares the input graphs, stars and choice of anchor types. The [orbit check and LRAT example](README.md) cover different parts of the argument. All 39,176 archived LRAT proofs were checked locally. Only an example from that archive is distributed here.

## Test one 70-word branch first

Save [the original package](../2026-12-16-A18-6-5/A18_6_5_Pruefpaket.zip) as `source70.zip` here. Keep LF line endings. Use Lean 4.19.0 on PATH.

```sh
python check_report.py
lean LinkBound70.lean
lean pilot/HoleBound.lean
python pilot/replay.py
python pilot/links.py
python pilot/crosscheck.py
```

[Root 23-0](pilot/links.py) uses two points X and Y occurring 20 times. For a saturated point let K count partners occurring with it fewer than five times. The chosen anchor maximizes K among saturated points. Here K(X) = 1. Its 80 partner incidences force sixteen counts of five and one zero. The same holds for Y. The five common blocks leave only point 15 available as the missing partner of Y.

The 15 extra blocks through Y must partition 90 uncovered pairs. [The replay](pilot/replay.py) validates six distinct solutions, blocks each one and checks the [LRAT refutation](pilot/remaining.lrat.b64) of the remaining CNF. A separate [clique enumeration](pilot/crosscheck.py) checks all 41,076 second links and recovers exactly these six after filtering. The certificate concerns the blocked formula only.

In every retained case all pairs avoiding point 15 already occur. Each saturated point other than 15 must therefore miss 15. For any other point with degree r and pair count t with 15, we have 5r + t ≤ 100. Indeed t = 0 for r = 20, and otherwise r ≤ 19 and t ≤ 5. Writing d for the degree of 15, summing gives 5(350 − d) + 4d ≤ 1700. This forces d ≥ 50, contradicting d ≤ 20. [HoleBound.lean](pilot/HoleBound.lean) checks the conditional arithmetic. The geometric assumptions and translation to CNF remain review obligations.

## Recheck all 65 roots

The first command below runs a separate Python enumeration of the second links. The two C programs share earlier enumeration code with [the first replay](REPLAY70.md). The new terminal search changes the final clique search and removes the third-centre K filter. **The second-link K filter remains active.** The 16 centre choices can overlap. Counts are search options, not distinct codes.

```sh
python extended/second.py 23-0
gcc -O3 -std=c11 extended/third.c -o extended/third
gcc -O3 -std=c11 extended/terminal.c -o extended/terminal
python extended/check.py 23-0
python extended/check.py 23-0 --terminal
```

On Windows use a compatible compiler with the output names `third.exe` and `terminal.exe`. To run the full checks, replace `23-0` with `all` and optionally add `--jobs 4`. Start in a clean working directory. The public front ends run whole roots. The original Windows run used smaller intervals for restartability. A single root can be rerun by name.

| Stage | Local observation | Inspect |
| --- | ---: | --- |
| Second links | 559,659 before K, 320,660 retained | [Python enumeration](extended/second.py) |
| Third links, 16 centres, both orders | 208,817,218 per traversal, 158,966,102 passing K | [Counts per root](extended/third_counts.json) |
| Terminal search, forward order | 208,817,218 options, 23,350,776,510 search nodes, zero witnesses | [Counts per root](extended/terminal_counts.json) |

The two third-link traversals used 846 intervals in total. The forward terminal run used 423. Both include roots 17-2 and 20-2. The [terminal engine](extended/terminal.c) uses a greedy colouring of the compatibility graph. A clique needing k more vertices must use a vertex outside the first k−1 independent colour classes. The engine branches backwards over those candidates. It passed 120 small graph comparisons against brute force. A separate local positive control recovered a valid 69-word code.

**Where review matters most:** show that every candidate survives the choice of maximum-K anchor and the 23-type to 65-root reduction. Then check correspondence of the search and the original code problem. Fingerprints check consistency, and a complete global exclusion certificate for 70 is still missing. A counterexample or a precise objection is welcome in [the 70 discussion](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1) or [the 71 discussion](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/2).
