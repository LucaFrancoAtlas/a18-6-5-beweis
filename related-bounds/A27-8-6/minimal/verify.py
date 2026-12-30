"""Audit launcher for Python 3.10+. No network. Minimal replay only."""
import argparse, hashlib, subprocess, sys, tempfile, time, os, shutil
from pathlib import Path
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit('Use Python 3.10+ without -O')
p=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
args=ap.parse_args()
def run(cmd,cwd=p,**opts):
    return subprocess.run(cmd,cwd=cwd,check=True,**opts)
def py(f,*args):
    print('\n--',f,flush=True)
    file=p/f
    run([sys.executable,'-B',file.name,*args],cwd=file.parent)
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
t=time.perf_counter()
lines=(p/'SHA256SUMS').read_text('ascii').splitlines()
for line in lines:
    h,f=line.split('  ',1)
    if not (p/f).resolve().is_relative_to(p) or digest(p/f)!=h:
        raise ValueError('Missing or changed file: '+f)
print('Integrity:',len(lines),'files. Checksums do not authenticate the publisher.',flush=True)
for f in ['cert30/check.py','cert28/check.py','core/count.py']:
    py(f)
print(f'\nMAIN CHECKS PASSED in {time.perf_counter()-t:.2f} s. Read Reduktion.md for the hand proof.',flush=True)
