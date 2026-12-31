# Symmetry cross-check

Run these commands from the directory containing `verify.sh`. The first step creates the 82 link lists. If it has already printed `PASS` in this checkout, start with the compiler command. The C++ program uses GCC with 128-bit integer support.

```sh
set -e
./verify.sh
g++ -std=c++17 -O3 crosscheck/symmetry.cpp -o work/symmetry
./work/symmetry > work/symmetry.txt
diff -u crosscheck/result.txt work/symmetry.txt
```

A successful run produces no diff. See [the recorded output](result.txt).

Starting from [the 82 classes](../classes.txt), the program tries all 933,120 permutations that preserve the partition into triples and fix the leftover point. For each compatible pair `(F_i, p F_j)` it keeps each distinct second family once. It compares all 681,509 labelled pairs with the Rust export, entry by entry, including order and file length.

Identifying images under permutations that preserve the first family gives 370,516 ordered representatives. Exchanging the centres takes `(i, j, p)` to `(j, i, inverse(p))`. For different types we keep the order `i < j`. For equal types we keep the smaller canonical image of the two orientations. Exactly 722 ordered representatives are fixed by the exchange, giving (370,516 + 722) / 2 = **185,619**.

The separate count of 646,556 maps with `i <= j` counts permutations before deduplicating equal images. The final representative count agrees with [yaosio's report](https://github.com/yaosio/open-math-agents/blob/b83b1e6fce30894cb794e706a7ee8d675dd6fa9a/research/cs/cwcode-18-6-5/RESULT.md). The comparison with that report is numerical. The certificate check in [PROOF.md](../PROOF.md) still uses every labelled pair.
