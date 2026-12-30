"""Compare complete labelled block systems, including the marked second pair.
Python 3.10+ and a C11 compiler supporting GCC's bit-count builtins.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import importlib.util
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REFERENCE = HERE.parent / "A27_133_Gegenpruefung"
CERT = HERE.parent / "minimal" / "cert28"
SHAPES = ("6", "42", "33", "222")
sys.dont_write_bytecode = True


def check(ok, why):
    if not ok:
        raise ValueError(why)


def missing_pairs(system):
    check(len(system) == 28 and len(set(system)) == 28, "block count")
    pairs, degrees = set(), Counter()
    for block in system:
        check(len(block) == len(set(block)) == 5 and 0 <= min(block) <= max(block) < 26,
              "block shape")
        degrees.update(block)
        for xy in combinations(sorted(block), 2):
            check(xy not in pairs, "repeated point pair")
            pairs.add(xy)
    full = sorted(x for x in degrees if degrees[x] == 6)
    return set(combinations(full, 2)) - pairs


def record(shape, mark, blocks):
    system = tuple(sorted(tuple(sorted(b)) for b in blocks))
    pair = tuple(sorted(mark))
    absent = missing_pairs(system)
    check(len(absent) == 3 and pair != (24, 25) and {pair, (24, 25)} <= absent,
          "incorrect mark")
    return shape, pair, system


def direct():
    source = (REFERENCE / "i2.c").read_text(encoding="utf-8")
    # Move the existing declaration earlier. Add a single print operation
    # per checked solution, keeping the original search and summary intact.
    declaration, place = 'static int P,R;', 'if(sols<=1)'
    check(source.count(declaration) == source.count(place) == 1, "changed C source")
    output = r'''printf("MARK %d %d",P,R);
  for(int j=0;j<28;j++)printf(" %u",(unsigned)blk[j]);
  putchar('\n');
  '''
    code = declaration + '\n' + source.replace(declaration, '').replace(place, output+place)
    result = []
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        cfile, prog = Path(tmp)/"emit.c", Path(tmp)/"emit"
        cfile.write_text(code, encoding="utf-8")
        subprocess.run([os.environ.get("CC", "cc"), "-O3", "-std=c11",
                        "-I", REFERENCE, cfile, "-o", prog], check=True)
        for shape in SHAPES:
            text = subprocess.check_output([prog, shape], text=True)
            count = 0
            for line in text.splitlines():
                if not line.startswith("MARK "):
                    continue
                p, r, *masks = map(int, line.split()[1:])
                check(all(0 <= m < 1<<26 for m in masks), "invalid mask")
                blocks = [tuple(x for x in range(26) if m >> x & 1) for m in masks]
                result.append(record(shape, (p, r), blocks))
                count += 1
            header = dict(field.split('=') for field in text.splitlines()[-1].split())
            check(header["typ"] == shape and int(header["loesungen"]) == count and
                  int(header.get("erweiterungen", 0)) == 0, "C output inconsistent")
    return result


def expanded():
    spec = importlib.util.spec_from_file_location('certificate28', CERT/"check.py")
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    original = checker.full_check
    result = []
    shape = mark = None
    maps = []

    class Reader(str):
        # Observe each record as the unmodified parser consumes it.
        def splitlines(self):
            nonlocal shape, mark, maps
            pending = 0
            for line in super().splitlines():
                if line.startswith("B "):
                    shape = line.split()[1]
                elif line.startswith("P "):
                    p, r, pending = map(int, line.split()[1:])
                    mark, maps = (p, r), []
                elif pending:
                    maps.append(tuple(ord(c)-97 for c in line))
                    pending -= 1
                yield line

    def observe(blocks):
        score = original(blocks)
        base = {frozenset(b) for b in blocks[:12]}
        for image in maps:
            # When the map transposes rows and columns, it must also
            # interchange the two distinguished points in the full system.
            extensions = []
            for tail in ((24,25), (25,24)):
                f = image + tail
                if {frozenset(f[x] for x in b) for b in base} == base:
                    extensions.append(f)
            check(len(extensions) == 1, "ambiguous extension of a board map")
            f = extensions[0]
            moved = [tuple(f[x] for x in b) for b in blocks]
            result.append(record(shape, tuple(f[x] for x in mark), moved))
        return score

    checker.full_check = observe
    stats, _ = checker.verify(Reader((CERT/"evidence.txt").read_text(encoding="ascii")))
    check(stats["witnesses"] == 17 and stats["marked_3"] == len(result),
          "incorrect number of expanded witnesses")
    return result


def equal_records(a, b):
    check(len(set(a)) == len(a) and len(set(b)) == len(b), "duplicate marked record")
    left, right = set(a), set(b)
    if left != right:
        raise ValueError(f"only direct {len(left-right)}, only certificate {len(right-left)}")


def main():
    a, b = direct(), expanded()
    equal_records(a, b)
    check(len(a) == 96, "unexpected size")
    # Equal-sized negative control: change which full pair is marked to an
    # invalid pair, preserving every block of every system.
    altered = list(b)
    altered[0] = (b[0][0], (24,25), b[0][2])
    try:
        equal_records(a, altered)
    except ValueError:
        pass
    else:
        raise ValueError("missed a changed mark")
    plain = Counter((s, full) for s, mark, full in a)
    check(len(plain) == 48 and set(plain.values()) == {2}, "multiplicity")
    for shape in SHAPES:
        print(shape, "direct", sum(s==shape for s,_,_ in a), "expanded", sum(s==shape for s,_,_ in b))
    print("Exact equality. Direct-only 0, certificate-only 0.")
    print("96 distinct marked records, 48 labelled systems after dropping the second mark.")
    print("Each system occurs twice. Equal-size negative control rejected.")
    if "--export" in sys.argv:
        for name, data in [("direct",a),("expanded",b)]:
            (HERE/(name+".jsonl")).write_text(
                ''.join(json.dumps(x,separators=(',',':'))+'\n' for x in sorted(data)),
                encoding='ascii')


if __name__ == "__main__":
    main()
