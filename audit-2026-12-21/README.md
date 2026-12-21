# Certificate audit · 21 December 2026

This directory records an AI-assisted computational audit of the proposed upper bound 71. It also contains self-contained Lean checks of three explicit lower-bound witnesses. Independent review is welcome.

## What was checked

* Lean 4.19.0 checked `Hamming69.lean` for three lists of 69 words on 18 coordinates, each of weight five and with pairwise Hamming distance at least six. The existence theorem uses the first witness. This confirms the known lower bound.
* The core enumeration yielded 901 labelled core masks with sorted deficits, including 645 anchor masks. The 48 graph types include 23 anchor types. Once the core is fixed, its degrees force the numbers of pendant vertices and the remaining isolated edges.
* For each anchor, a recurrence counts partitions of the selected point's 15 neighbours into admissible triples. Separately, explicit leave-preserving permutations fixing that point expand the supplied representatives. The reached sets were disjoint and their sizes matched the recurrence **for every type**. In total 39,176 representatives cover 4,726,816 stars. This establishes coverage computationally and does not require the generators to produce the full automorphism group.
* The local archive recorded accepted LRAT certificates for all 39,176 distinct residual CNFs. This includes 129 final cases with new unit-propagation proofs after the original checker rejected those traces. A separate reconstruction matched every stored CNF byte for byte and verified the stored proof hashes. The local JSONL inventory SHA-256 is `4a70a58f12b125edd5ece353447cfe10def933fc4b6a3df463676eff42cf7c86`. Only one example proof is included here. The inventory fingerprint alone cannot verify the other certificates.

## Reproduce from this directory

Use Python 3.10+ with assertions enabled and Lean 4.19.0. Download the [pinned source archive](https://codeload.github.com/LucaFrancoAtlas/a18-6-5-beweis/zip/3595d7bff5d10db0b4d6b1e6b57742c0c64737db) as `source71.zip`. Only JSON data from that archive are read.

```sh
lean Hamming69.lean
lean IncidenceBounds71.lean
lean Anchor71.lean
python orbit_audit71.py
python core_cover71.py
python rebuild71.py 46 1
python -c "import base64,hashlib,pathlib; b=base64.b64decode(pathlib.Path('example.lrat.b64').read_bytes()); assert hashlib.sha256(b).hexdigest()=='bcef27c786a26b428ab2b9947f6134b8a078d08e128292b88cb40978ba2d94d0'; pathlib.Path('example.lrat').write_bytes(b)"
lean --run CheckLRAT.lean anchor_46_star_00001.cnf example.lrat
```

Expected example CNF SHA-256 is `45ed5a069c70434b51df137519f8964d688842cc0614a681d1d96c7d6bf6300b`. Expected checker output includes `LEAN_LRAT_VERIFIED`. Use the type and zero-based star index in `rebuild71.py` to generate further instances. Each of the 90 remaining edges must occur exactly once. An edge with no possible block gives an empty clause.

## Scope

`Anchor71.lean` proves the arithmetic implication from the stated incidence identities. `IncidenceBounds71.lean` proves conditional counting lemmas. The geometric identities, link bound, completeness arguments and encoding soundness still need to be joined in a formal proof. The LRAT checks use a compiled checker with a project DIMACS reader. They are separate from an end-to-end Lean theorem. The 70-word exclusion remains a separate research claim.
