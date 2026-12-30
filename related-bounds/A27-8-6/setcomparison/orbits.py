"""Optional additional isomorphism check on the verified labelled systems."""
from itertools import permutations, product
import json
from compare import HERE, check, missing_pairs


def canonical(blocks):
    return tuple(sorted(tuple(sorted(b)) for b in blocks))


def arrays(system,x,y):
    rows = [set(b)-{x} for b in system if x in b]
    cols = [set(b)-{y} for b in system if y in b]
    check(len(rows)==len(cols)==6, "axes")
    return [{i:next(iter(r&c)) for i,r in enumerate(rows) if r&c} for c in cols]


def images(seed,fixed):
    target = arrays(seed,24,25)
    for pair in ([(24,25)] if fixed else missing_pairs(seed)):
        for x,y in permutations(pair):
            source = arrays(seed,x,y)
            for row in permutations(range(6)):
                options = [[c for c in target if set(c)=={row[i] for i in col}]
                           for col in source]
                if not all(options):
                    continue
                for assignment in product(*options):
                    m = {x:24,y:25}
                    for col,new in zip(source,assignment):
                        for i,p in col.items():
                            m[p] = new[row[i]]
                    if sorted(m.values()) != list(range(26)):
                        continue
                    yield canonical([[m[p] for p in b] for b in seed])


def main():
    raw = (HERE/'direct.jsonl').read_text(encoding="ascii")
    check(raw==(HERE/'expanded.jsonl').read_text(encoding="ascii"), "different exports")
    systems = {canonical(json.loads(s)[2]) for s in raw.splitlines()}
    check(len(systems)==48,"expected 48 systems")
    for fixed in (True,False):
        left = set(systems)
        sizes = []
        while left:
            initial = min(left)
            orbit = set(images(initial,fixed))
            check(initial in orbit and orbit <= left, "incomplete orbit")
            sizes.append(len(orbit))
            left -= orbit
        print("Fixed first pair" if fixed else "Unrestricted point permutations",
              "orbit sizes",sorted(sizes))


if __name__ == "__main__":
    main()
