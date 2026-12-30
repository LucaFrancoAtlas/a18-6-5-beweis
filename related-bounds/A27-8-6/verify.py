"""Offline replay of the short note. Python 3.10+ without -O."""
import argparse,sys,subprocess,tempfile,os,hashlib,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
if not __debug__ or sys.version_info<(3,10): raise SystemExit('Python 3.10+ without -O required.')
p=Path(__file__).resolve().parent
a=argparse.ArgumentParser(description=__doc__)
a.add_argument('--cross',action='store_true',help='enable separate C 28-set search and controls')
a.add_argument('--full',action='store_true',help='also run all four long C 30-set searches')
a.add_argument('--jobs',type=int,choices=(1,2,3,4),default=2)
args=a.parse_args()
start=time.perf_counter()
for line in (p/'SHA256SUMS').read_text('ascii').splitlines():
    digest,rel=line.split('  ',1)
    target=(p/rel).resolve()
    if not target.is_relative_to(p) or hashlib.sha256(target.read_bytes()).hexdigest()!=digest:
        raise ValueError('missing or changed file '+rel)
def py(f):
    print('Running',f,flush=True)
    subprocess.run([sys.executable,'-B',p/f],check=True,cwd=p)
src=p/'A27_133_Gegenpruefung'
def compare(actual,name):
    expected=(src/name).read_text('utf8')
    if actual!=expected: raise ValueError('Report mismatch: '+name)
    print('Matched',name,flush=True)
py('minimal/verify.py')
py('unique/check.py')
py('setcomparison/orbits.py')
compare(subprocess.check_output([sys.executable,'-B',src/'ident.py',p/'minimal/core/q5.json'],text=True),'zaehlformel.txt')
if args.cross or args.full:
    py('setcomparison/compare.py')
    with tempfile.TemporaryDirectory() as td:
        def run(tool,*params):
            return subprocess.check_output([Path(td)/tool,*map(str,params)],text=True)
        for t in ('i1','i2'):
            subprocess.run([os.environ.get('CC','gcc'),'-O3','-march=native','-std=c11',src/(t+'.c'),'-o',Path(td)/t],check=True)
        grids=(6,42,33,222)
        compare(''.join(run('i2',g) for g in grids),'lauf_28_bloecke.txt')
        checks=''.join(run('i1',g,t,'sub',k,s) for s in (1,2)
                       for g,t,k in [(42,6,60),(6,5,70),(222,4,50),(33,5,65)])
        checks+=run('i1',42,16,'plant',150,7)
        if checks!=(src/'kontrollen.txt').read_text('utf8'):
            print('Different rand() sequence or counts. Check results. Original controls used Linux/glibc.')
            print(checks)
        compare(checks,'kontrollen.txt')
        if args.full:
            print('Starting long 30-set runs',flush=True)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                results=''.join(pool.map(lambda g:run('i1',g,18),grids))
            compare(results,'lauf_30_bloecke.txt')
            print(results)
print('All requested checks passed. Seconds:',round(time.perf_counter()-start,2))
