"""Independent checker for the supplied four-board certificate. Python 3.10+."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


class Invalid(ValueError):
    pass


def check(ok, message):
    if not ok:
        raise Invalid(message)


def ids(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def board(shape):
    """The occupied cells are numbered 0..23 in row-major order."""
    holes = set()
    offset = 0
    for length in map(int, shape):
        cycle = list(range(offset, offset + length))
        holes.update(zip(cycle, cycle))
        holes.update(zip(cycle, cycle[1:] + cycle[:1]))
        offset += length
    cells = [(r, c) for r in range(6) for c in range(6) if (r, c) not in holes]
    axes = [frozenset(i for i, rc in enumerate(cells) if rc[d] == value)
            for d in (0, 1) for value in range(6)]
    check(len(cells) == 24 and all(len(a) == 4 for a in axes), 'board')
    pairs = set(combinations(range(24), 2))
    for a in axes:
        pairs.difference_update(combinations(sorted(a), 2))
    check(len(pairs) == 204, 'pair count')
    lines = [xs for xs in combinations(range(24), 5)
             if all(pair in pairs for pair in combinations(xs, 2))]
    lines.sort(key=lambda xs: sum(1 << x for x in xs))
    check(len(lines) == 672, 'matching count')
    # Represent a set of line indices by a Python integer. Two matchings
    # conflict precisely when they contain at least one common cell pair.
    through = [0] * 24
    by_pair = Counter()
    for i, line in enumerate(lines):
        for x in line:
            through[x] |= 1 << i
        for xy in combinations(line, 2):
            by_pair[xy] |= 1 << i
    full = (1 << len(lines)) - 1
    adj = [full] * len(lines)
    for i, line in enumerate(lines):
        for xy in combinations(line, 2):
            adj[i] &= ~by_pair[xy]
    return axes, pairs, lines, through, adj


def fours(possible, adj, used=0):
    """All compatible increasing quadruples, independently of exact cover."""
    if used.bit_count() == 4:
        yield used
        return
    while possible.bit_count() >= 4 - used.bit_count():
        first = possible & -possible
        possible ^= first
        yield from fours(possible & adj[first.bit_length() - 1], adj, used | first)


def tree(data, pool, need, adj):
    # The first uncolored vertex of a hypothetical clique determines a
    # unique child. All colored vertices are retained if adjacent.
    offset = nodes = 0

    def visit(pool, need):
        nonlocal offset, nodes
        check(need > 0, 'clique found')
        nodes += 1
        limit = offset + pool.bit_count()
        check(limit <= len(data), 'missing subtree')
        classes = [0] * (need - 1)
        branches = []
        for i in ids(pool):
            mark = data[offset]
            offset += 1
            if mark == '-':
                branches.append(i)
                continue
            c = '0123456789ABC'.find(mark)
            check(0 <= c < need - 1, 'bad color')
            check(not (classes[c] & adj[i]), 'adjacent vertices share color')
            classes[c] |= 1 << i
        for i in branches:
            visit(pool & adj[i], need - 1)
            pool ^= 1 << i

    visit(pool, need)
    check(offset == len(data), 'trailing proof data')
    return nodes


def verify(text):
    stream = iter(text.splitlines())

    def read():
        value = next(stream, None)
        check(value is not None, 'incomplete certificate')
        return value

    stats = []
    for shape in ('6', '42', '33', '222'):
        axes, _, lines, through, adj = board(shape)
        index = {line: i for i, line in enumerate(lines)}
        b, label, z = read().split()
        pivot = int(z)
        check(b == 'B' and label == shape and 0 <= pivot < 24, 'bad board record')

        def perm():
            image = [ord(c)-97 for c in read()]
            check(sorted(image) == list(range(24)), 'bad permutation')
            for start in (0, 6):
                moved = {frozenset(image[j] for j in a) for a in axes[start:start+6]}
                check(moved in (set(axes[:6]), set(axes[6:])), 'invalid axis image')
            return image

        check(len({perm()[pivot] for _ in range(7)}) == 7, 'pivot coverage')
        remaining = {tuple(ids(star)) for star in fours(through[pivot], adj)}
        count = len(remaining)
        roots = nodes = 0
        while remaining:
            header = read().split()
            check(len(header) == 6 and header[0] == 'R', 'missing root')
            rep = tuple(map(int, header[1:5]))
            check(rep in remaining, 'invalid representative')
            weight = int(header[-1])
            check(1 <= weight <= len(remaining), 'bad weight')
            for _ in range(weight):
                g = perm()
                check(g[pivot] == pivot, 'pivot moved')
                mapped = tuple(sorted(index[tuple(sorted(g[x] for x in lines[i]))]
                                      for i in rep))
                check(mapped in remaining, 'duplicate or invalid image')
                remaining.remove(mapped)
            check(rep not in remaining, 'representative omitted')
            pool = ((1 << len(lines))-1) ^ through[pivot]
            for i in rep:
                pool &= adj[i]
            nodes += tree(read(), pool, 14, adj)
            roots += 1
        stats.append((shape, count, roots, nodes))
    check(read() == 'END' and next(stream, None) is None, 'bad terminator')
    return stats


if __name__ == '__main__':
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('evidence.txt')
    result = verify(source.read_text('ascii'))
    for shape, count, roots, nodes in result:
        print(f'{shape}: {count} stars, {roots} representatives, {nodes} coloring nodes')
    print('PASS: no board admits 18 matchings with pairwise intersection at most one.')
