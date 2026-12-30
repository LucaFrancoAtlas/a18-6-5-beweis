# Independent inversion of the grid transport

Run from the parent directory with Bash, GNU coreutils and GNU g++ supporting C++17.

    bash audit_restore/run.sh /absolute/path/to/residual

The input directory must contain scan.txt, the corresponding pending files, the source files r5 through r70 except r29, and cores.bin. The binary records use the original little-endian 16-bit and 32-bit layouts. No source or generated file in residual is changed.

The verifier processes the 283 scan jobs in the order of scan.txt and reads each accepted hit alongside its corresponding core. The first four fields identify the original type, second centre y, third centre z and source index. It reads the indicated source record and requires the same 52 ordered blocks at the start of the core.

To recover the inverse relabelling, the program uses the first centre x = 20. The ordered blocks through x avoiding z give 23 or 24 surviving rows. For each of the 18 other points it records the set of row positions containing that point. These signatures contain at least four positions and are distinct, since two points appearing together twice in the link of x would give a repeated triple. Matching the original and transported signatures recovers the inverse bijection. The program checks uniqueness explicitly. It does not call the grid canonicalizer.

The recovered bijection must restore all projected blocks in their original order. The grid identifier independently determines both triple families. They are compared as sets with the source projections of blocks through z, taking account of an exchange of the two families when the first is smaller. Each of the remaining 16, 17 or 18 quadruples is decoded, mapped back, joined to z and compared to its original-label block in the core. All padding, centre degrees, degrees in the link of z and the absence of repeated triples are checked.

The audit matched 123,026 hits from 4,073 distinct positive queries. The smaller first family required an exchange for 2,108 hits. The verifier checks the number of records per file, rejects duplicate query groups or duplicate hits, and rejects five intentional in-memory changes. Its scope is the exact correspondence of reported hits and saved cores. It does not repeat the search for all hits.

A successful run agrees with expected.txt, prints OK and returns exit code zero.
