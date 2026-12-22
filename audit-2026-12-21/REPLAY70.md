# Replay of the 70-word search

Neither traversal found a 70-word witness in the 65 supplied root cases under the stated reductions. The 846 chunks include both directions. The 559,659 second links (320,660 retained) count each root once. Both traversals share the same C implementation. This computational cross-check is neither an end-to-end Lean proof nor a global UNSAT certificate.

## Reproduce

In this directory, copy the [original archive](../2026-12-16-A18-6-5/A18_6_5_Pruefpaket.zip) unchanged to `source70.zip`. Use Python 3.11+ with assertions enabled and a fresh working directory without a prior `replay70/` folder. For example, on Linux with GCC:

```sh
gcc -O3 -std=c11 -o search70 search70.c
python resume70.py
python resume70.py --verify
```

On Windows, build `search70.exe` instead. Rerun the first Python command after an interruption with the same executable and inputs. Verification checks the local chunks and generated `replay70/result70.json`. Compare its `results` with [the published report](result70.json). A different binary hash can change the report hash.

Published report SHA-256: `6c15c33978893534cf588db07eb3bdb9d40a46c9c2fe354ea276142167a30f65`.
