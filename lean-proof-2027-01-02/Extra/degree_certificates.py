"""Reproduce the point-bound witnesses and compare them with the distributed Lean sources.

This optional generator uses only Python's standard library. The proof does not
trust this program, its output order, or any of the numbers printed here.
Running it reads the supplied witnesses without rewriting them.
"""
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).parent
STARS = [[585, 1169, 4385, 43009], [585, 4241, 9249, 18689], [585, 4241, 9249, 35073]]
TRIPLES = [7 << (3 * i) for i in range(5)]


def candidates(star):
    for four in combinations(range(1, 16), 4):
        mask = sum(1 << x for x in four)
        if all((t & mask).bit_count() <= 1 for t in TRIPLES + star):
            yield mask


def build(words):
    neighbours = [sum(1 << i for i, t in enumerate(words) if (s & t).bit_count() <= 1)
                  for s in words]
    pairs = []
    for a, b in combinations(range(1, 16), 2):
        pair = (1 << a) + (1 << b)
        mask = sum(1 << j for j, t in enumerate(words) if t & pair == pair)
        if mask:
            pairs.append((mask, a + 16 * b))

    def search(active, k):
        if k == 0:
            raise ValueError("A packing was found")
        uncovered = active
        labels = []
        for _ in range(k - 1):
            if not uncovered:
                break
            group, byte = max(pairs, key=lambda p: (uncovered & p[0]).bit_count())
            labels.append(byte)
            uncovered &= ~group

        def split(rest, avail):
            if not rest:
                return avail, k, None, None, None, 1, 1, bytes([0] + labels)
            j = rest.bit_length() - 1
            rest -= 1 << j
            reduced = avail - (1 << j)
            yes = search(reduced & neighbours[j], k - 1)
            no = split(rest, reduced)
            points = tuple(i for i in range(16) if words[j] >> i & 1)
            tag = sum(x << (4 * i) for i, x in enumerate(points))
            bits = 8 * len(yes[-1])
            header = tag.to_bytes(2, "little") + bits.to_bytes(3, "little")
            data = header + yes[-1] + no[-1]
            return (avail, k, yes, no, points, 1 + yes[5] + no[5],
                    1 + max(yes[6], no[6]), data)

        return split(uncovered, active)

    return search((1 << len(words)) - 1, 12)


def source(st, words, tree):
    ordered = sorted(words)
    perm = [ordered.index(w) for w in words]
    columns = sum(1 << (256 * p + j)
                  for j, w in enumerate(ordered) for p in range(16) if w >> p & 1)
    lines = [f"""import PivotBase
namespace BitCheck.S{st}
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def C : Nat := {hex(columns)}
def R : List Nat := {STARS[st]}
def U : Nat := {(1 << len(words)) - 1}
"""]

    def emit(node):
        avail, k, yes, no, pts, size, depth, data = node
        v = sum(1 << j for i, j in enumerate(perm) if avail >> i & 1)
        if size < 630:
            value = hex(int.from_bytes(data, "little"))
            rhs = f".eval {depth} {value} (by decide +kernel)"
        else:
            left, right = emit(yes), emit(no)
            rhs = f'.branch {" ".join(map(str, pts))} (by decide) {left} {right}'
        name = f"row{len(lines)}"
        lines.append(f"theorem {name} : Dead C {k} {v} := {rhs}")
        return name

    root = emit(tree)
    lines.append(f"""
theorem checked : Dead C 12 U := {root}
#print axioms checked
theorem sound_table : good C U (A18.prolong R) = true := by decide +kernel
#print axioms sound_table
end BitCheck.S{st}
""")
    return "\n".join(lines)


def verify(name, text):
    if (HERE / (name + ".lean")).read_text(encoding="utf-8") != text:
        raise ValueError("Source mismatch for " + name)
    print("Matched", name + ".lean")


def check_middle(text):
    # Split the six independent sets of subtrees to limit kernel memory.
    lines = text.splitlines()
    head = lines[:8]
    groups = [[] for _ in range(6)]
    sizes = [0] * len(groups)
    other = []
    for line in lines[8:]:
        if ".eval" in line:
            j = sizes.index(min(sizes))
            groups[j].append(line)
            sizes[j] += len(line)
        else:
            other.append(line)
    ending = ["end BitCheck.S1", ""]
    verify("PivotCol", "\n".join(head + ending))
    imports = []
    for j, rows in enumerate(groups):
        name = f"Pivot1{j}"
        imports.append("import " + name)
        verify(name, "\n".join(["import PivotCol"] + head[1:4] + rows + ending))
    verify("PivotOne", "\n".join(imports + head[1:4] + other + [""]))


if __name__ == "__main__":
    for st, star in enumerate(STARS):
        words = list(candidates(star))
        tree = build(words)
        print(f"Star {st}, {len(words)} candidates, {tree[5]} nodes, depth {tree[6]}")
        data = source(st, words, tree)
        if st == 1:
            check_middle(data)
        else:
            verify(f"Pivot{st}", data)
