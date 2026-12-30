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


def pencils(p, r, through, adj):
    def pack(group):
        allowed = (1 << len(adj)) - 1
        for i in ids(group):
            allowed &= adj[i]
        return tuple(ids(group)), group, allowed
    return [pack(group) for group in fours(through[p] & ~through[r], adj)]


def full_check(blocks):
    """Check all original pairs, then try ALL 26 choose 5 extensions."""
    check(len(blocks) == 28, 'block count')
    used = set()
    degrees = Counter()
    for block in blocks:
        check(len(set(block)) == 5 and set(block) <= set(range(26)), 'bad block')
        degrees.update(block)
        for pair in combinations(sorted(block), 2):
            check(pair not in used, 'repeated pair')
            used.add(pair)
    full = [i for i in range(26) if degrees[i] == 6]
    missing = [xy for xy in combinations(full, 2) if xy not in used]
    for candidate in combinations(range(26), 5):
        check(any(xy in used for xy in combinations(candidate, 2)), 'extendible')
    check(2 <= len(missing) <= 3, 'uncovered full pairs')
    return len(missing)


def proof(record, possible, fixed, lines, adj, stats, weight):
    """Consume one prefix-encoded tree. No branching heuristic is trusted."""
    pos = 0

    def visit(available, selected, need):
        nonlocal pos
        check(pos < len(record), 'missing node')
        tag = record[pos]
        pos += 1
        if need == 0:
            check(tag == 'W' and not available, 'missing witness')
            score = full_check(fixed + [lines[i] for i in selected])
            stats['witnesses'] += 1
            stats['marked_' + str(score)] += weight
        elif tag == 'C':
            classes = [0] * (need - 1)
            for i in ids(available):
                check(pos < len(record), 'short coloring')
                color = ord(record[pos]) - ord('0')
                pos += 1
                check(0 <= color < len(classes), 'color out of bounds')
                check(not classes[color] & adj[i], 'improper coloring')
                classes[color] |= 1 << i
            stats['colorings'] += 1
        elif tag == 'S':
            end = record.find(':', pos)
            check(end > pos and record[pos:end].isdigit(), 'bad branch')
            ix = int(record[pos:end])
            pos = end + 1
            check(ix < available.bit_count(), 'branch outside candidate list')
            i = tuple(ids(available))[ix]
            visit(available & adj[i], selected + [i], need - 1)
            visit(available ^ (1 << i), selected, need)
            stats['splits'] += 1
        else:
            raise Invalid('unexpected node')

    visit(possible, [], 8)
    check(pos == len(record), 'unused suffix')


def verify(text):
    records = iter(text.splitlines())
    stats = Counter()
    details = {}
    for shape in ('6', '42', '33', '222'):
        check(next(records, '') == 'B ' + shape, 'missing or wrong board')
        axes, remaining, lines, through, adj = board(shape)
        original = [a | {24 + i // 6} for i, a in enumerate(axes)]
        previous = stats.copy()
        while remaining:
            header = next(records, '').split()
            check(len(header) == 4 and header[0] == 'P', 'missing pair class')
            p, r, weight = map(int, header[1:])
            check((p, r) in remaining and 1 <= weight <= len(remaining), 'bad pair')
            # Any permutation preserving the two axis families, possibly
            # swapping them, extends to the two distinguished points.
            for _ in range(weight):
                image = [ord(c) - ord('a') for c in next(records, '')]
                check(sorted(image) == list(range(24)), 'not a permutation')
                mapped = [frozenset(image[x] for x in a) for a in axes]
                check((set(mapped[:6]), set(mapped[6:])) in
                      [(set(axes[:6]), set(axes[6:])), (set(axes[6:]), set(axes[:6]))],
                      'invalid symmetry')
                target = tuple(sorted((image[p], image[r])))
                check(target in remaining, 'duplicate or invalid pair image')
                remaining.remove(target)
            check((p, r) not in remaining, 'representative not covered')
            stats['pairs'] += weight
            stats['representatives'] += 1
            left = pencils(p, r, through, adj)
            right = pencils(r, p, through, adj)
            for a, _, allow_a in left:
                for b, mask_b, allow_b in right:
                    if mask_b & ~allow_a:
                        continue
                    fixed = original + [lines[i] for i in a + b]
                    proof(next(records, ''), allow_a & allow_b, fixed,
                          lines, adj, stats, weight)
                    stats['roots'] += 1
                    stats['marked_roots'] += weight
        details[shape] = stats - previous
    check(next(records, '') == 'END' and next(records, None) is None, 'bad end')
    return stats, details


if __name__ == '__main__':
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('evidence.txt')
    stats, details = verify(source.read_text(encoding='ascii'))
    for shape, counts in details.items():
        print(shape, dict(counts))
    print('TOTAL', dict(stats))
    print('PASS: at most 3 uncovered full pairs. Every system with >=2 is maximal.')
