"""Optional checks. The short proof is entirely in order.txt and check.py."""
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import sys
import check
import derive


def count_misses(source):
    links, roots, masks = derive.load(source)
    singles = Counter()
    partners = [s for s in range(1 << 17) if s.bit_count() >= 7]
    for t, target in links.items():
        rows = set()
        for key in roots:
            if key[0] == t:
                for p in derive.maps(roots[key], target):
                    rows.add((key, 1 << p[16], derive.image(masks[key], p)))
        for s in partners:
            hit = {key for key, y, m in rows if s & y and not s & m}
            if not hit:
                raise ValueError(('uncovered set', t, s))
            if len(hit) == 1:
                singles.update(hit)
    if singles.keys() != roots.keys() or singles[1, 1] != 86475:
        raise ValueError(('unexpected omission results', singles))
    print('All', len(links)*len(partners), 'pairs covered under the regenerated maps.')
    print('Gaps after deleting one start, allowing all regenerated maps for every other start')
    print('type  branch  missing sets')
    for (t,b), n in sorted(singles.items()):
        print('%4d %7d %13d' % (t,b,n))


def mutations(source, cert):
    with TemporaryDirectory() as work:
        path = Path(work)
        for name in ('roots', 'masks', 'links.txt'):
            (path / name).write_bytes((source / name).read_bytes())
        out = path / 'test.txt'
        lines = cert.read_text().splitlines()
        out.write_text('\n'.join(lines)+'\n')
        check.check(path,out)

        def reject(rows, reason):
            out.write_text('\n'.join(rows)+'\n')
            try:
                check.check(path,out)
            except ValueError as failure:
                if reason not in str(failure):
                    raise
                print('Rejected test case:', reason)
            else:
                raise ValueError(('mutation accepted', reason))

        reject(lines[:-1], 'expected 11 distinct partners')
        reject([lines[0], lines[0], *lines[2:]], 'duplicate partner')
        row = lines[0].split()
        row[2], row[3] = row[3], row[2]
        reject([' '.join(row), *lines[1:]], 'wrong link image')
        row[2] = row[3]
        reject([' '.join(row), *lines[1:]], 'bad permutation')
        row = list(map(int,lines[0].split()))
        masks = list(check.read(path/'masks', 3))
        masks = [(t,b,1 if (t,b) == tuple(row[:2]) else m) for t,b,m in masks]
        (path/'masks').write_text(''.join(f'{t} {b} {m}\n' for t,b,m in masks))
        reject(lines, 'mask not earlier')


if __name__ == '__main__':
    data = Path(sys.argv[1])
    mutations(data, Path(sys.argv[2]))
    count_misses(data)
