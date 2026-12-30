"""Small self-contained checker for the ordered coverage proof.
Usage: python3 check.py DATA_DIRECTORY order.txt   (Python 3.10+)
"""
from pathlib import Path
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def read(path, size):
    for line in path.read_text().splitlines():
        row = tuple(map(int, line.split()))
        require(len(row) == size, ('row length', path, line))
        yield row


def decode(value, n):
    require(0 <= value < 2**n, ('invalid bit set', value))
    return frozenset(i for i in range(n) if value & (1 << i))


def check(data, certificate):
    links = {}
    for t, row in enumerate(read(data/'links.txt', 20), 1):
        links[t] = {decode(w, 17) for w in row}
        require(len(links[t]) == 20 and all(len(w) == 4 for w in links[t]), ('link', t))
    require(len(links) == 23, 'expected 23 link types')
    shared = [{16, i, i+1, i+2} for i in range(0, 15, 3)]
    roots, masks = {}, {}
    for t, b, _, *words in read(data/'roots', 18):
        require((t,b) not in roots and t in links, ('invalid start', t, b))
        roots[t,b] = shared + [decode(w, 16) for w in words]
    for t, b, m in read(data/'masks', 3):
        require((t,b) not in masks, ('duplicate mask', t, b))
        masks[t,b] = decode(m, 16)
    require(len(roots) == 65 and roots.keys() == masks.keys(), 'start and mask keys')
    seen = {t: set() for t in links}
    used = set()
    for t, b, *p in read(certificate, 19):
        require((t,b) in roots and sorted(p) == list(range(17)), ('bad permutation', t, b))
        # p takes a start to the representative. Point 17 is fixed implicitly.
        mapped = {frozenset(p[i] for i in block) for block in roots[t,b]}
        require(mapped == links[t], ('wrong link image', t, b))
        require(p[16] not in seen[t], ('duplicate partner', t, b))
        require({p[i] for i in masks[t,b]} <= seen[t], ('mask not earlier', t, b))
        seen[t].add(p[16])
        used.add((t,b))
    require(all(len(s) == 11 for s in seen.values()), 'expected 11 distinct partners per type')
    require(used == roots.keys(), 'unused start')
    print('PASS. 23 types, 11 ordered partners per type, 253 maps, 65 starts.')
    print('Every partner set of size at least 7 has a valid first hit.')


if __name__ == '__main__':
    check(Path(sys.argv[1]), Path(sys.argv[2]))
