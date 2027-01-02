"""Run after the main build, using python3 Extra/check_degree.py -j 3."""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("-j", type=int, default=3, help="concurrent Lean processes")
args = parser.parse_args()
if args.j < 1:
    parser.error("-j must be positive")
source = Path(__file__).parent.resolve()
common = source.parent / "work" / "olean"
if not (common / "A18" / "Result.olean").is_file():
    raise SystemExit("Run python3 check.py build before this check.")
out = source.parent / "work" / "degree"
out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (out, common))))
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.28.0," not in version:
    raise SystemExit("Use the Lean version given in lean-toolchain.")
print(version, flush=True)

start = time.monotonic()
def build(name):
    t = time.monotonic()
    text = (source / (name + ".lean")).read_text(encoding="utf-8")
    if re.search(r"\b(sorry|sorryAx|admit|native_decide)\b|^\s*(axiom|unsafe|partial)\b", text, re.M):
        raise SystemExit("Unexpected token in " + name)
    proc = subprocess.run(["lean", "-j1", "-M", "2300", "-s", "65536",
                           "-o", str(out / (name + ".olean")), name + ".lean"],
                          cwd=source, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    if proc.returncode:
        raise SystemExit(name + " failed\n" + proc.stdout)
    for line in proc.stdout.splitlines():
        if "depends on axioms:" in line:
            axioms = set(line.partition("[")[2].partition("]")[0].split(", "))
            if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit(line)
    if "sorryAx" in proc.stdout:
        raise SystemExit("Unexpected proof hole")
    if name == "Independent":
        for decl in ["three_checks", "degree_le20", "binary_upper72", "binary_reduction"]:
            if f"'A18.Independent.{decl}' depends on axioms:" not in proc.stdout:
                raise SystemExit("Missing axiom report for " + decl)
    print(f"{name}.lean {time.monotonic()-t:.3f}s\n" + proc.stdout, end="", flush=True)

chunks = ["Pivot1" + str(i) for i in range(6)]
phases = [
    ["Degree", "PivotBase"],
    ["PivotCol", "PivotSound"],
    [*chunks, "Pivot0", "Pivot2"],
    ["PivotOne"],
    ["Independent"],
]
with cf.ThreadPoolExecutor(max_workers=args.j) as pool:
    for phase in phases:
        list(pool.map(build, phase))
print(f"POINT BOUND KERNEL BUILD {sum(map(len, phases))} modules {time.monotonic()-start:.3f}s")
