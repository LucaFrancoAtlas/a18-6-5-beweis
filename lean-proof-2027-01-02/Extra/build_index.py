"""Build the 92 checked data chunks and their aggregation, after check.py build."""
import argparse, concurrent.futures as cf, os, re, subprocess, time
from pathlib import Path as P

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('-j',type=int,default=3)
args=ap.parse_args()
env=dict(os.environ,LEAN_PATH='work/olean')
def compile_module(name):
    t=time.monotonic()
    run=subprocess.run(['lean','-j1','-M','2400','-o',f'work/olean/{name}.olean',f'{name}.lean'],
        env=env,text=True,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if run.returncode or 'sorryAx' in run.stdout:
        raise RuntimeError(run.stdout)
    for m in re.finditer(r'depends on axioms: \[(.*?)\]',run.stdout):
        if not set(m[1].split(', '))<={'propext','Quot.sound','Classical.choice'}:
            raise RuntimeError(run.stdout)
    print(f'{name} {time.monotonic()-t:.3f}s\n{run.stdout}',end='',flush=True)

start=time.monotonic()
compile_module('A18/IndexCore')
with cf.ThreadPoolExecutor(max_workers=args.j) as pool:
    list(pool.map(compile_module,[f'A18/Idx{n:03}' for n in range(92)]))
compile_module('A18/IndexData')
compile_module('A18/Number')
compile_module('IndexMain')
print(f'INDEX BUILD 96 modules {time.monotonic()-start:.3f}s')
