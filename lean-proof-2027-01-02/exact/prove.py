"""Kernel proof of A(18,6,5) = 69. Run after the base stages (see README.md).

python3 exact/prove.py -j 4          all 82 classes, then the theorem
python3 exact/prove.py --only 4      one class
python3 exact/prove.py --negative    rejection test of the finished theorem

Interrupting is safe. Finished modules are kept in work/exact.
About 3.5 GB of memory per job."""
import argparse, concurrent.futures as cf, lzma, os, re, shutil, subprocess, sys, time
from pathlib import Path
here=Path(__file__).resolve().parent;root=here.parent
sys.path.insert(0,str(here))
from emit import emit
done=root/'work'/'exact';tmp=root/'work'/'exact-src';logs=root/'work'/'exact-logs'
sep=os.pathsep
OK={'propext','Classical.choice','Quot.sound'}
def lean(src,out,cwd,extra=()):
    env=dict(os.environ,LEAN_PATH=sep.join(map(str,[*extra,done,root/'work'/'checked',root/'work'/'olean'])))
    text=Path(cwd,src).read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b',text,re.M):raise SystemExit(f'forbidden token in {src}')
    p=subprocess.run(['lean','-j1','-s','1000000','-o',str(out),src],cwd=cwd,env=env,text=True,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode or 'sorry' in p.stdout:raise RuntimeError(f'{src}\n{p.stdout[:3000]}')
    for m in re.finditer(r'depends on axioms: \[(.*?)\]',p.stdout,re.S):
        if not set(re.split(r',\s*',m[1]))<=OK:raise RuntimeError(p.stdout)
    return p.stdout
def one(k):
    M=f'C{k:02}'
    if (done/f'{M}.olean').exists():return k,0
    t=time.time();d=tmp/f'{k:02}';shutil.rmtree(d,ignore_errors=True)
    data=root/'work'/'exact-data'
    for n in ('tree','bcert'):
        (data/n).mkdir(parents=True,exist_ok=True)
        (data/n/f'{k:02}.bin').write_bytes(lzma.decompress((here/n/f'{k:02}.bin.xz').read_bytes()))
    r=emit(k,d,classes=root/'classes.txt',tree=data/'tree',bc=data/'bcert');log=''
    for m in r['mods']:log+=lean(f'{m}.lean',d/f'{m}.olean',d,[d])
    for m in r['mods']:shutil.move(d/f'{m}.olean',done/f'{m}.olean')   # the last one marks completion
    shutil.rmtree(d);(logs/f'{M}.txt').write_text(log,encoding='utf-8');return k,time.time()-t
def negative():
    f=tmp/'False68.lean'
    for v,good in ((69,True),(68,False)):
        f.write_text(f'import Exact\nexample : A18.A_18_6_5 = {v} := Packed.exact_value\n')
        try:lean(f.name,tmp/'x.olean',tmp);ok=True
        except RuntimeError as e:ok=False;msg=str(e)
        if ok!=good or (not good and '68' not in msg):raise SystemExit('negative control failed')
    print('accepted for 69, rejected for 68')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('-j',type=int,default=2);ap.add_argument('--only',type=int);ap.add_argument('--negative',action='store_true');a=ap.parse_args()
    for d in (done,tmp,logs):d.mkdir(parents=True,exist_ok=True)
    if a.negative:negative();raise SystemExit
    v=subprocess.check_output(['lean','--version'],text=True)
    if 'version 4.28.0,' not in v:raise SystemExit('Use Lean 4.28.0')
    for m in ('Lanes','Checker','Bounds','Glue','Special'):
        if not (done/f'{m}.olean').exists():lean(f'{m}.lean',done/f'{m}.olean',here)
    ks=range(82) if a.only is None else [a.only];n=0
    with cf.ThreadPoolExecutor(a.j) as pool:
        for f in cf.as_completed([pool.submit(one,k) for k in ks]):
            k,s=f.result();n+=1;print(f'class {k:02} proved {s:.0f}s ({n}/{len(ks)})',flush=True)
    if a.only is None:
        out=lean('Exact.lean',done/'Exact.olean',here);(logs/'Exact.txt').write_text(out,encoding='utf-8');print(out);negative()
