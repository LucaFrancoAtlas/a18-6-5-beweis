"""Recount both R1 cases for A(18,6,5). Run with Python 3.10+.

This independent local check uses only the standard library. The row labels
are the five triples of the first partition. Each column represents a triple
of the second partition, with two omitted rows. Occupied cells are the
fifteen points. A further block must meet each row and column at most once.
Two such blocks are compatible if their intersection has size at most one.

Scope: this checks the finite R1 step only. It does not check the 65 global
searches. Written with AI assistance, 30 December 2026.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement

POINTS = range(5)
EDGES = list(combinations(POINTS, 2))


def omission_classes():
    """A loopless 2-regular multigraph on five vertices has cycles 5 or 3+2."""
    for edges in combinations_with_replacement(EDGES, 5):
        if all(sum(i in edge for edge in edges) == 2 for i in POINTS):
            name = "5-cycle" if len(set(edges)) == 5 else "triangle + double edge"
            yield name, edges


def candidates(edges):
    cells = [(r, c) for c, edge in enumerate(edges) for r in POINTS if r not in edge]
    if len(cells) != 15:
        raise ValueError("Invalid omission pattern")
    return [frozenset(block) for block in combinations(cells, 4)
            if len({r for r, c in block}) == len({c for r, c in block}) == 4]


def count_cliques(blocks):
    # Only later indices are allowed. Each compatible family has just one
    # increasing order. After the ninth block count every possible tenth.
    n = len(blocks)
    later = [sum(1 << j for j in range(i + 1, n)
                 if len(blocks[i] & blocks[j]) <= 1) for i in range(n)]
    counts = [0, 0]

    def visit(available, need):
        if need == 0:
            counts[0] += 1
            counts[1] += available.bit_count()
            return
        while available.bit_count() >= need:
            bit = available & -available
            available -= bit
            visit(available & later[bit.bit_length() - 1], need - 1)

    visit((1 << n) - 1, 9)
    return tuple(counts)


def main():
    multiplicity = Counter()
    representatives = {}
    sizes = {}
    for name, edges in omission_classes():
        blocks = candidates(edges)
        multiplicity[name] += 1
        representatives.setdefault(name, (edges, blocks))
        sizes.setdefault(name, set()).add(len(blocks))
    expected = {"5-cycle": (12, 95, 430, 0), "triangle + double edge": (10, 96, 944, 0)}
    if set(expected) != set(representatives):
        raise SystemExit("Unexpected classification")
    print("Omission graph | labelled patterns | candidates | 9-cliques | 10-cliques")
    for name, wanted in expected.items():
        edges, blocks = representatives[name]
        result = (multiplicity[name], len(blocks), *count_cliques(blocks))
        print(name, *result, sep=" | ")
        print("  Omitted row pairs by column:", edges)
        if result != wanted or sizes[name] != {len(blocks)}:
            raise SystemExit("Mismatch in " + name)
    print("PASS. Neither R1 pattern permits ten compatible blocks.")


if __name__ == "__main__":
    main()
