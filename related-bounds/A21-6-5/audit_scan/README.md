# Independent residual join on 21 points

The program reads all 168 grid groups from the binary files in `db/` and `bucket/`. It requires GNU C++17 with OpenMP, Bash and the same little-endian data layout used by the generators. It has no dependency on the trie scanner, its headers, its job manifest or the grid canonicalization routines.

From the directory containing `audit_scan/` and `residual/`, run either command.

```bash
bash audit_scan/run.sh solve residual new_pending
bash audit_scan/run.sh verify residual
```

The first command creates a new directory of hits from the two input directories alone. The target directory must be absent. The second command recomputes all hits and compares each complete binary file, including order and multiplicity, against `residual/pending/`. A third argument to `verify` selects a different directory of hits. The default thread count is three. Set `OMP_NUM_THREADS` to change it. Both commands check all job totals against `report.txt` and finish with `AUDIT SCAN OK` on success.

## Why the join is exact

Two projected sets conflict exactly when both contain some triple. For each batch of at most 512 queries, the program constructs 816 bit vectors indexed by triples on 18 points. Bit i is one precisely when query i contains no projected set covering that triple. Positions beyond the batch are zero. The four triple vectors of each candidate quadruple are intersected. The resulting bit vector selects every query compatible with that quadruple.

For every database row the program intersects these vectors over its 16 to 18 quadruples. It starts with the eight even positions from 0 to 14 and stops early only if the intersection is empty. Every remaining set bit gives one hit. Iterating all rows in each batch covers the entire Cartesian product within each grid. The five-billion comparison threshold only controls output file names and grouping.

## Result and scope

The 15,381,500 rows and 6,323,070 queries give 1,284,812,640,217 within-grid pairs. Exactly 4,073 queries admit 123,026 hits. All 283 generated files match the original output byte for byte. The independent output digests appear in `pending.sha256`. Run `sha256sum -c /path/to/audit_scan/pending.sha256` inside a generated directory to check the files separately. The report columns give file name, database rows, queries, Cartesian product size, queries with a hit and total hits. Rows of a split grid recur in several jobs and are counted once in the final database total.

This test assumes the supplied local catalogues and routing are correct. It checks the complete join of those inputs. The existence of a hit by itself does not establish a completion.
