"""Audit the 65-start and conditional 56-start reductions. Python 3.10+."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import executable
from math import comb

here = Path(__file__).resolve().parent
starts, cov = here / 'starts', here / 'coverage'


def require(condition, label):
    if not condition:
        raise ValueError(label)


def rows(path):
    return [tuple(map(int, row.split())) for row in path.read_text().splitlines()]


def keyed(path):
    data = rows(path)
    index = {r[:2]: r for r in data}
    require(len(data) == len(index) == 65, path.name)
    return index


def main():
    for line in (here / 'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        require(sha256((here / name).read_bytes()).hexdigest() == digest, name)
    for name in ('roots', 'masks'):
        require((starts / name).read_bytes() == (cov / 'data' / name).read_bytes(), name)
    run([executable, '-B', cov/'check.py', cov/'data', cov/'order.txt'], check=True)
    links = rows(cov / 'data' / 'links.txt')
    keep = set()
    for t, link in enumerate(links, 1):
        # The degree at each of the 17 partners counts its blocks with the centre.
        deficit = [5 - sum((b >> i) & 1 for b in link) for i in range(17)]
        require(min(deficit) >= 0 and sum(deficit) == 5, ('deficits', t))
        positive = sorted(d for d in deficit if d)
        if len(positive) >= 4 or positive == [1, 2, 2]:
            keep.add(t)
    excluded = set(range(1, 24)) - keep
    require(excluded == {17, 20, 21, 22, 23}, 'excluded types')
    roots = set(keyed(starts/'roots'))
    selected = {k for k in roots if k[0] in keep}
    order = [r for r in rows(cov/'order.txt') if r[0] in keep]
    require(Counter(r[0] for r in order) == {t: 11 for t in keep}, 'restricted coverage')
    require({r[:2] for r in order} == selected and len(selected) == 56, 'restricted starts')
    # No row within any retained type is removed. Thus every earlier mask
    # dependency verified for those types is preserved without reordering.
    number = sum(comb(17, k) for k in range(7, 18))
    print('All types:', len(links), 'maps:', 11*len(links), 'subset cases:', len(links)*number)
    print('Conditional on K221: types', len(keep), 'starts', len(selected),
          'maps', len(order), 'subset cases', len(keep)*number)
    print('Excluded only as FIRST centres:', sorted(excluded))
    with (starts/'old.csv').open(newline='') as f:
        data = list(csv.DictReader(f))
        old = {(int(r['type']), int(r['branch'])): int(r['third_options']) for r in data}
    require(len(data) == len(old) == 65 and set(old) == roots, 'earlier keys')
    first = keyed(starts/'main.txt')
    other = keyed(starts/'alternate.txt')
    require(set(first) == set(other) == roots, 'keys')
    for key in sorted(roots):
        require(first[key][:9] == other[key][:9], ('different counts', key))
        require(0 <= first[key][5] <= old[key], ('third count', key))
    totals = (sum(old.values()), sum(first[k][5] for k in roots),
              sum(first[k][5] for k in selected))
    require(totals == (208817218, 151013366, 108600000), 'recorded options')
    print('Recorded third-centre counts (unmasked, masked, masked + K221):', *totals)
    run([executable, '-B', here/'r1_counts.py'], check=True)
    print('PASS. Neither the global searches nor the finite K221 subcases were rerun here.')


if __name__ == '__main__':
    main()
