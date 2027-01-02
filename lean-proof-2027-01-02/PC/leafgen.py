"""Generate ordinary Lean kernel proofs of individual partner certificates.

generate(i, project, dest, limit=None) returns module names in build order.
The final module PCxx exports F, rows and verified : A18.Verified F rows.
A balanced pick : Nat → Code with theorem pick_cert checks every return value.
The rows are in the precise order of the links file. A prefix test uses
the same interface, and does not assert completeness of the partner list.
Use separate output directories for prefix tests and complete builds.
"""
import argparse
import lzma
from pathlib import Path
import struct

CHUNK = 8
FANOUT = 32


def _header(ns, imports):
    return "".join(f"import {m}\n" for m in imports) + f"""
namespace {ns}
open A18 GroupBound
set_option maxHeartbeats 0
set_option maxRecDepth 8192
"""


def _base(ns, f, base):
    return _header(ns, ["A18.Rows"]) + f"""
def F : Code := {f}
def pool0 : Code := {base}
theorem listed_class : F ∈ classes := by decide +kernel
theorem base_eq : base F = pool0 := by decide +kernel

theorem done_nil : Verified F [] := by
  intro b hb
  contradiction

theorem done_cons {{b : Code}} {{bs : List Code}} (h : Certified F b)
    (ht : Verified F bs) : Verified F (b :: bs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hm
  · exact h
  · exact ht _ hm

theorem done_append {{xs ys : List Code}} (h : Verified F xs)
    (k : Verified F ys) : Verified F (xs ++ ys) := by
  intro g hg
  rcases List.mem_append.mp hg with hx | hy
  · exact h _ hx
  · exact k _ hy

#print axioms base_eq
end {ns}
"""


def _fits(w, blocks):
    return all((w & b).bit_count() <= 2 for b in blocks)


def _first(idx, project):
    classes = (project / "classes.txt").read_text(encoding="utf-8").splitlines()
    if not 0 <= idx < len(classes):
        raise ValueError(f"class index {idx} out of range")
    f = [int(x) for x in classes[idx].split()]
    fixed = [7 << (3*i) for i in range(5)] + f
    base = [w for w in range(65536) if w.bit_count() == 5 and _fits(w, fixed)]
    return f, base


def _read_cert(data, start, pool):
    """Return (groups, unit or None, next offset). Empty pools use no byte."""
    if not pool:
        return [], None, start
    if start >= len(data):
        raise ValueError(f"missing certificate at byte {start}")
    if data[start] != 255:
        end = start + len(pool)
        if end > len(data):
            raise ValueError(f"truncated partition at byte {start}")
        bins = [[] for _ in range(34)]
        for w, c in zip(pool, data[start:end]):
            if c >= len(bins):
                raise ValueError(f"invalid colour {c} at byte {start}")
            bins[c].append(w)
        return [g for g in bins if g], None, end
    n_groups, = struct.unpack_from("<H", data, start + 1)
    pos = start + 3
    groups = []
    paid = [0] * len(pool)
    for _ in range(n_groups):
        weight, size = struct.unpack_from("<IB", data, pos)
        pos += 5
        indices = struct.unpack_from(f"<{size}H", data, pos)
        pos += 2 * size
        if not weight or not size or len(set(indices)) != size or max(indices) >= len(pool):
            raise ValueError(f"invalid weighted group near byte {pos}")
        for i in indices:
            paid[i] += weight
        groups.append((weight, [pool[i] for i in indices]))
    unit = min(paid)
    if unit == 0:
        raise ValueError(f"uncovered word at byte {start}")
    return groups, unit, pos


def _cells(idx, project, base, limit):
    data = lzma.decompress((project / "certificates" / f"{idx:02}.bin.xz").read_bytes())
    links = (project / "links" / f"{idx:02}.links").read_bytes()
    if not links or len(links) % 30:
        raise ValueError("a nonempty table of 15 little-endian 16-bit masks is required")
    total = len(links) // 30
    take = total if limit is None else min(limit, total)
    # This cache is only a way to propose each pool in ascending order.
    # Every pool equality is checked directly by the Lean kernel.
    masks = {}
    full = (1 << len(base)) - 1
    pos = 0
    prev = None
    for n in range(take):
        g = struct.unpack_from("<15H", links, 30*n)
        if prev is not None and g <= prev:
            raise ValueError(f"duplicate or unordered link {n}")
        prev = g
        bits = full
        for b in g:
            if b not in masks:
                masks[b] = sum(1 << i for i, w in enumerate(base) if (b & w).bit_count() <= 2)
            bits &= masks[b]
        pool = []
        while bits:
            pool.append(base[(bits & -bits).bit_length() - 1])
            bits &= bits - 1
        groups, unit, pos = _read_cert(data, pos, pool)
        yield n, list(g), pool, groups, unit
    if take == total and pos != len(data):
        raise ValueError(f"{len(data) - pos} trailing bytes in class {idx}")


def _leaf(cell):
    n, g, pool, groups, unit = cell
    s = f"""
def G{n} : Code := {g}
def pool_{n} : Code := {pool}
theorem partner{n} : Partners F G{n} := partner_sound (by decide +kernel)
theorem pool_eq{n} : candidates F G{n} = pool_{n} := by
  unfold candidates
  rw [base_eq]
  decide +kernel
"""
    if unit is None:
        return s + f"""def groups{n} : List Code := {groups}
theorem accept{n} : plain pool_{n} groups{n} = true := by decide +kernel
theorem cert{n} : Certified F G{n} := plain_cell pool_eq{n} accept{n}
"""
    return s + f"""def evidence{n} : Cert := ⟨{unit}, {groups}⟩
theorem accept{n} : closedFast pool_{n} evidence{n} = true := by decide +kernel
theorem cert{n} : Certified F G{n} := weighted_cell pool_eq{n} accept{n}
"""


def _picker(ns):
    return _header(ns, [ns + "Base"]) + """
/-- The fallback is a checked row. Only a single small chunk is scanned. -/
def withinChunk (xs : List Code) (d : Code) (i : Nat) : Code :=
  xs[i]?.getD d

theorem within_ok {xs : List Code} {d : Code} (h : Verified F xs)
    (hd : Certified F d) (i : Nat) : Certified F (withinChunk xs d i) := by
  unfold withinChunk
  cases he : xs[i]? with
  | none => exact hd
  | some g => exact h _ (List.mem_of_getElem? he)

/-- A split may change which checked row is picked. The tree independently
checks that the row is a permutation of the branch being certified. -/
def dispatch (n : Nat) (left right : Nat → Code) (i : Nat) : Code :=
  if Nat.blt i n then left i else right (Nat.sub i n)

theorem dispatch_ok (n : Nat) {left right : Nat → Code}
    (hl : ∀ i, Certified F (left i)) (hr : ∀ i, Certified F (right i)) (i : Nat) :
    Certified F (dispatch n left right i) := by
  unfold dispatch
  split
  · exact hl _
  · exact hr _
""" + f"end {ns}\n"


def _part(ns, key, cells):
    names = ", ".join(f"G{c[0]}" for c in cells)
    body = _header(ns, [ns + "Lookup"]) + "".join(map(_leaf, cells))
    proof = "done_nil"
    for n, *_ in reversed(cells):
        proof = f"done_cons cert{n} ({proof})"
    return body + f"""
def rows{key} : List Code := [{names}]
theorem verified{key} : Verified F rows{key} :=
  {proof}
def pick{key} : Nat → Code := withinChunk rows{key} G{cells[0][0]}
theorem pick_cert{key} (i : Nat) : Certified F (pick{key} i) :=
  within_ok verified{key} cert{cells[0][0]} i

end {ns}
"""


def _joined(keys, span):
    """At each level, only its final child may be shorter than span."""
    if len(keys) == 1:
        k = keys[0]
        return "rows" + k, "verified" + k, "pick" + k, "pick_cert" + k
    m = len(keys)//2
    xs, hx, l, hl = _joined(keys[:m], span)
    ys, hy, r, hr = _joined(keys[m:], span)
    return (f"({xs} ++ {ys})", f"(done_append {hx} {hy})",
            f"(dispatch {m*span} {l} {r})", f"(dispatch_ok {m*span} {hl} {hr})")


def _join(ns, key, keys, span):
    body = _header(ns, [ns + k for k in keys])
    expr, pf, pick, hpick = _joined(keys, span)
    body += f"""
def rows{key} : List Code := {expr}
theorem verified{key} : Verified F rows{key} :=
  {pf}
def pick{key} : Nat → Code := {pick}
theorem pick_cert{key} (i : Nat) : Certified F (pick{key} i) :=
  {hpick} i
"""
    if not key:
        body += """
theorem exclude (G : Code) (hG : G ∈ rows) (S : Code) : ¬ Residual F G S :=
  (verified G hG).exclude S

#check verified
#check pick_cert
#print axioms verified
#print axioms pick_cert
#print axioms exclude
"""
    return body + f"end {ns}\n"


def generate(idx, project, dest, limit=None):
    """Emit the shared base, independent leaf chunks and their balanced joins.

    Return the module names in topological order, suitable for building with
    LEAN_PATH set to the destination and the project containing A18.Rows.
    The separate search proof must show Listed F rows to claim completeness.
    """
    if limit is not None and (not isinstance(limit, int) or limit < 1):
        raise ValueError("a checked fallback needs a positive limit or None")
    project, dest = Path(project), Path(dest)
    ns = f"PC{idx:02}"
    f, base = _first(idx, project)
    dest.mkdir(parents=True, exist_ok=True)
    modules = []

    def emit(key, text):
        name = ns + key
        path = dest / f"{name}.lean"
        if not path.exists() or path.read_text(encoding="utf-8") != text:
            path.write_text(text, encoding="utf-8")
        modules.append(name)
        return key

    emit("Base", _base(ns, f, base))
    emit("Lookup", _picker(ns))
    keys, chunk = [], []
    for cell in _cells(idx, project, base, limit):
        chunk.append(cell)
        if len(chunk) == CHUNK:
            key = f"Part{len(keys):05}"
            keys.append(emit(key, _part(ns, key, chunk)))
            chunk = []
    if chunk:
        key = f"Part{len(keys):05}"
        keys.append(emit(key, _part(ns, key, chunk)))
    span = CHUNK
    level = 0
    while len(keys) > FANOUT:
        following = []
        for start in range(0, len(keys), FANOUT):
            key = f"Join{level:02}x{len(following):05}"
            following.append(emit(key, _join(ns, key, keys[start:start+FANOUT], span)))
        keys = following
        level += 1
        span *= FANOUT
    emit("", _join(ns, "", keys, span))
    return modules


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("idx", type=int)
    parser.add_argument("project", type=Path)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    for module in generate(args.idx, args.project, args.dest, args.limit):
        print(module)
