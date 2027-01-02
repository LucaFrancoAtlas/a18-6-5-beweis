"""Reproducible proof stages after check.py build and Extra/build_index.py."""
import argparse, concurrent.futures as cf, os, re, subprocess, time
from pathlib import Path as P

root=P(__file__).resolve().parent
objects=root/'work'/'checked'
common=root/'work'/'olean'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[objects,common])))
permitted={'propext','Classical.choice','Quot.sound'}

def check(src):
    code=src.read_text(encoding="utf-8")
    if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b',code,re.M):
        raise ValueError(f'Unexpected token in {src.name}')

def compile_one(src):
    check(src)
    t=time.monotonic()
    out=objects/(src.stem+'.olean')
    run=subprocess.run(['lean','-j1','-s','65536','-M','3500','-o',str(out),src.name],
          env=env,cwd=src.parent,text=True,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if run.returncode or 'sorryAx' in run.stdout or 'declaration uses' in run.stdout:
        raise RuntimeError(src.name+' failed\n'+run.stdout[:3000])
    for m in re.finditer(r'depends on axioms: \[(.*?)\]',run.stdout):
        if not set(m[1].split(', '))<=permitted:
            raise RuntimeError(run.stdout)
    print(f'{src.name} {time.monotonic()-t:.3f}s\n{run.stdout}',end='',flush=True)

def build(files,jobs):
    t=time.monotonic()
    objects.mkdir(exist_ok=True,parents=True)
    pending={src.stem:src for src in files}
    if not pending or len(pending)!=len(files): raise ValueError('bad source module list')
    deps={}
    for name,file in pending.items():
        check(file)
        deps[name]=set(re.findall(r'^import (\w+)$',file.read_text(encoding='utf-8'),re.M)) & pending.keys()
    done=set()
    active={}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            ready=sorted([name for name in pending if deps[name]<=done],
                         key=lambda n:('Unit' in n,n))
            for name in ready[:jobs-len(active)]:
                active[pool.submit(compile_one,pending.pop(name))]=name
            if not active: raise ValueError('cyclic dependencies')
            for r in cf.wait(active,return_when=cf.FIRST_COMPLETED)[0]:
                r.result()
                done.add(active.pop(r))
    print(f'KERNEL BUILD {len(files)} modules {time.monotonic()-t:.3f}s',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('stage',choices=['classes','partner02','ends','sample44','all'])
    ap.add_argument('-j',type=int,default=3)
    a=ap.parse_args()
    if a.j<1: ap.error('Use a positive number of workers')
    source={'classes':'AC','partner02':'PC','ends':'Ends','sample44':'Sample44'}
    todo=list(source) if a.stage=='all' else [a.stage]
    for s in todo:
        files=sorted(f for f in (root/source[s]).glob('*.lean') if not f.stem.startswith('Branch'))
        print(f'STAGE {s}: {len(files)} modules',flush=True)
        build(files,a.j)
