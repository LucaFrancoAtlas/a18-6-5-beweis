These programs produced the certificates. Nothing in the proof depends on them, since the checker rebuilds everything. They are research code and are included for transparency.

1. `classify.cpp` lists the 82 families (one more number per line gives the order of the symmetry group).
2. `gen.cpp` lists all pairs and looks for at most 34 plain groups. `./gen 0 1` runs all classes and writes to `cert2/`. Byte 255 marks a case it did not solve.
3. `dump.cpp` and `merge.py` find weighted groups for those cases by linear optimisation (NumPy, SciPy). Every accepted result is tested in whole numbers.

About 40 minutes on two cores in total.
