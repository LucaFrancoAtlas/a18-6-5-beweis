# Proposed upper bound A(21,6,5) ≤ 117

Luca Franco · AI-assisted computational argument for independent review

The [argument](PROOF.md) seeks to exclude 118 five-element subsets of a 21-element set with no repeated triple. It leaves attainment of 117 open. No priority claim is made. The five known full designs are credited in the proof. Some supporting technical notes in `base/` are in German.

## Reproduction

Run from the extracted directory with Bash, GNU coreutils, findutils, awk and Python 3.10 or later. Leave assertions enabled and unset `PYTHONOPTIMIZE`.

```bash
bash check.sh
```

The quick check verifies the file manifest, develops the five full link designs, checks all 71 high-degree templates and their group data, and reconciles stored counts for the two final branches. It does not repeat the search.

```bash
JOBS=2 OMP_NUM_THREADS=2 bash check.sh full
```

For the full run use little-endian x86-64 Linux with BMI2, GNU g++ with C++17 and OpenMP, several GB of executable temporary space and a budget of several CPU-hours. Use the top-level script. It stages the inputs in a temporary directory, reconstructs the local catalogues and the reductions, and runs both final branches with their additional checks. Intermediate files are removed on exit. The scripts in subdirectories expect the preceding stages to have supplied their inputs.

The archive contains input data, sources, compact output tables and SHA-256 digests of the larger outputs. These include the 91,167-link catalogue, the 10,747 high-point edges and the final batches of 143,012 and 123,026 cases. Large files are regenerated in full mode. The digest for `cores.bin` covers uncompressed bytes. Require exit status zero and the matching final message `A21 QUICK OK (inputs and summaries only)` or `A21 FULL OK`.

## Review status

During packaging the quick check passed. The larger reference files were checked against their digests, and the Python consistency checks for the high-point edges, pairs, exceptional type and both final branches passed on those records. The new standalone full sequence has not been run end to end. In the earlier calculations the single-30 branch was replayed in stages after correcting the order of an audit. The two-29 branch was replayed from the local catalogues in one run.

Independent review of catalogue completeness, alignment, symmetry reductions and local exclusion tests remains necessary. The checksums establish byte agreement only. This package supplies no formal proof certificate.
