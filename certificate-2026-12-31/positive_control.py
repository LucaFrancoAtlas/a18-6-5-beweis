"""End-to-end positive control. Needs numpy.
Takes a real 68-word code and the 69-word codes, applies the renaming of PROOF.md step 2 to every pair
of full points that share five words, and follows the code through class list, link list and certificate.
Usage: python3 positive_control.py classes.txt CERT_DIR LINK_DIR codes.json"""
import json, sys
from itertools import combinations, permutations, product
import numpy as np
classes = [tuple(map(int, l.split())) for l in open(sys.argv[1])]
index = {c: i for i, c in enumerate(classes)}
G = np.array([[3 * p[i] + s[i][k] for i in range(5) for k in range(3)] + [15]
              for p in permutations(range(5)) for s in product(permutations(range(3)), repeat=5)])
bits = 1 << G
keys = np.array([sum(b ** 3 for b in c) for c in classes])
FIVE = [w for w in range(65536) if w.bit_count() == 5]
cache = {}
def load(c):
    """Links, candidate base and the certificate offset of every case of class c."""
    if c not in cache:
        raw = np.fromfile(f'{sys.argv[3]}/{c:02}.links', '<u2').reshape(-1, 15).astype(np.int32)
        data = open(f'{sys.argv[2]}/{c:02}.bin', 'rb').read()
        base = np.array([w for w in FIVE if all((w & (7 << 3 * i)).bit_count() < 3 for i in range(5))
                         and all((w & f).bit_count() < 3 for f in classes[c])], dtype=np.int32)
        size = np.concatenate([(np.bitwise_count(base[None, :, None] & part[:, None, :]) < 3).all(2).sum(1)
                               for part in np.array_split(raw, len(raw) // 500 + 1)])
        at, offset = 0, []
        for n in range(len(raw)):
            offset.append(at)
            if data[at] != 255: at += int(size[n]); continue
            m = int.from_bytes(data[at + 1:at + 3], 'little'); at += 3
            for _ in range(m): at += 5 + 2 * data[at + 4]
        assert at == len(data)
        cache[c] = raw, data, base, offset
    return cache[c]
def paid(c, link, rest):
    """Each remaining code word must be a candidate, and no group may be used twice.
    Returns (number of groups or total weight, total paid by the code)."""
    raw, data, base, offset = load(c)
    pos = np.flatnonzero((raw == link).all(1))
    assert len(pos) == 1, 'family G missing from the list'
    pool = [int(w) for w in base[(np.bitwise_count(base[:, None] & raw[pos[0]]) < 3).all(1)]]
    assert set(rest) <= set(pool), 'code word missing from the candidates'
    at = offset[pos[0]]
    if data[at] != 255:
        used = [data[at + pool.index(w)] for w in rest]
        assert len(set(used)) == len(used), 'two code words in one group'
        return len(set(data[at:at + len(pool)])), len(used)
    total = use = 0
    m = int.from_bytes(data[at + 1:at + 3], 'little'); at += 3
    for _ in range(m):
        k, size = int.from_bytes(data[at:at + 4], 'little'), data[at + 4]
        member = {pool[int.from_bytes(data[at + 5 + 2 * i:at + 7 + 2 * i], 'little')] for i in range(size)}
        assert len(member & set(rest)) <= 1, 'two code words in one group'
        total += k; use += k * len(member & set(rest)); at += 5 + 2 * size
    return total, use
for name, code in json.load(open(sys.argv[4])).items():
    words = [sum(1 << p for p in w) for w in code]
    assert all((a & b).bit_count() <= 2 for a, b in combinations(words, 2)) and all(w.bit_count() == 5 for w in words)
    deg = [sum(w >> p & 1 for w in words) for p in range(18)]
    pairs = [(x, y) for x in range(18) for y in range(18) if x != y and deg[x] == deg[y] == 20
             and sum(w >> x & w >> y & 1 for w in words) == 5]
    seen, tight = set(), 0
    for x, y in pairs:
        common = [w for w in words if w >> x & w >> y & 1]
        order = [p for w in common for p in range(18) if w >> p & 1 and p not in (x, y)]
        z = next(p for p in range(18) if p not in order + [x, y])
        new = {p: i for i, p in enumerate(order + [z, y, x])}
        r = [sum(1 << new[p] for p in range(18) if w >> p & 1) for w in words]
        F = [w - (1 << 17) for w in r if w >> 17 & 1 and not w >> 16 & 1]
        H = [w - (1 << 16) for w in r if w >> 16 & 1 and not w >> 17 & 1]
        rest = [w for w in r if w < 65536]
        im = np.stack([bits[:, [p for p in range(16) if b >> p & 1]].sum(1) for b in F], 1)
        key, hit = (im ** 3).sum(1), None           # order-free fingerprint, confirmed exactly below
        for k in np.flatnonzero(np.isin(key, keys)):
            row = tuple(sorted(map(int, im[k])))
            if row in index: hit = (index[row], k); break
        assert hit, 'family F missing from the class list'
        g = G[hit[1]]; mv = lambda b: sum(1 << int(g[p]) for p in range(16) if b >> p & 1)
        have, use = paid(hit[0], np.array(sorted(map(mv, H))), [mv(w) for w in rest])
        assert use <= have
        tight += use == have
        seen.add(hit[0])
    print(f'{name}: {len(words)} words, full points {deg.count(20)}, ordered pairs tested {len(pairs)}, classes met {sorted(seen)}, certificates used up completely {tight}')
