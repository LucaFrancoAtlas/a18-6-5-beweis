"""Quick consistency checks only. Run with Python 3.11+."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
base = Path(__file__).resolve().parent
raw = (base / "result70.json").read_bytes()
assert sha256(raw).hexdigest() == "6c15c33978893534cf588db07eb3bdb9d40a46c9c2fe354ea276142167a30f65"
d = json.loads(raw)
for key, path in [("engine_sha256","search70.c"), ("runner_sha256","resume70.py")]:
    assert sha256((base / path).read_bytes()).hexdigest() == d["identity"][key], path
assert d["status"] == "COMPUTATIONAL_CROSSCHECK_COMPLETE"
assert (d["chunks"], d["directions"]) == (846, 2)
rows = d["results"]
assert len(rows) == len({r[0] for r in rows}) == d["roots"] == 65
assert all(0 <= r[2] <= r[1] for r in rows)
assert [sum(r[i] for r in rows) for i in [1,2]] == [559659,320660]
words = d["control69"]
assert len(words) == 69 and all(0 < w < 2**18 and w.bit_count()==5 for w in words)
assert min((x ^ y).bit_count() for x,y in combinations(words,2)) >= 6
print("PASS: file hashes, 65 rows, link totals and 2346 distances. Search not replayed.")
