"""Reproducible build and negative controls. Run in the directory containing A18.lean."""
import argparse, concurrent.futures as cf, hashlib, lzma, os, re, subprocess, sys, time
from pathlib import Path as P

work=P('work')
env=dict(os.environ,LEAN_PATH=str(work/'olean'))
def run(cmd, failure=False):
    p=subprocess.run(list(map(str,cmd)),env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     text=True,encoding='utf-8',errors='replace')
    if (p.returncode!=0)!=failure:
        print(p.stdout,flush=True)
        raise RuntimeError('unexpected return code '+str(p.returncode)+' for '+str(cmd))
    return p.stdout

def dependencies(file):
    return [P(name.replace('.','/')+'.lean') for name in
            re.findall(r'^import (A18[.\w]*)',file.read_text(encoding='utf8'),re.M)]

def closure(top):
    result=set()
    def visit(f):
        if f in result: return
        result.add(f)
        for sub in dependencies(f): visit(sub)
    visit(top)
    return result

def compile_one(src, codegen):
    start=time.monotonic()
    out=(work/'olean'/src).with_suffix('.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    cmd=['lean','-j2','-s','65536','-M','3600','-o',out]
    if codegen: cmd+=['-c',work/'c'/(src.stem+'.c')]
    buf=run(cmd+[src])
    for line in buf.splitlines():
        if 'depends on axioms:' in line:
            axioms=set(line.split('[')[1].split(']')[0].split(', '))
            if not axioms <= {'propext','Quot.sound','Classical.choice'}:
                raise RuntimeError(line)
    if 'sorryAx' in buf or 'declaration uses' in buf:
        raise RuntimeError('unexpected proof hole')
    return time.monotonic()-start,buf

def build(jobs):
    start=time.monotonic()
    (work/'c').mkdir(parents=True,exist_ok=True)
    (work/'olean').mkdir(parents=True,exist_ok=True)
    version=run(['lean','--version']).strip()
    print(version,flush=True)
    if 'version 4.28.0,' not in version: raise RuntimeError('Use version from lean-toolchain')
    files=closure(P('A18.lean'))
    more=set(P('A18').glob('*.lean'))-files-set(P('A18').glob('Idx???.lean'))-{P('A18/IndexCore.lean'),P('A18/IndexData.lean'),P('A18/Number.lean')}
    if more: raise ValueError(f'not imported by audit entry point: {more}')
    code=closure(P('Extra/RunChecks.lean'))
    for src in files:
        if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\b',
                     src.read_text(encoding='utf-8'),re.M):
            raise ValueError(f'unexpected token in {src}')
    pending={src:set(dependencies(src)) for src in files}
    finished=set()
    active={}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            ready=sorted([f for f in pending if pending[f]<=finished],
                         key=lambda f:(f.stem not in ['Pilot02','Weighted','Rows'],str(f)))
            for f in ready[:jobs-len(active)]:
                active[pool.submit(compile_one,f,f in code)]=f
                del pending[f]
            if not active: raise ValueError('cyclic dependencies')
            for task in cf.wait(active,return_when=cf.FIRST_COMPLETED)[0]:
                f=active.pop(task)
                secs,msg=task.result()
                print(f'{f.as_posix()} {secs:.3f}s',flush=True)
                if msg: print(msg,end='',flush=True)
                finished.add(f)
    print(f'KERNEL BUILD {len(files)} modules {time.monotonic()-start:.3f}s',flush=True)
    print('The reduction has two unproved Boolean premises. See #check above.',flush=True)

def tools():
    start=time.monotonic()
    for name in ['RunChecks','Enumerate','Replay']:
        src=P('Extra')/(name+'.lean')
        deps=closure(src)
        print(run(['lean','-c',work/'c'/(name+'.c'),src]),end='')
        cs=[work/'c'/(f.stem+'.c') for f in sorted(deps)]
        print(run(['leanc','-O3','-DNDEBUG','-o',work/name,*cs]),end='')
        print('Built',name,flush=True)
    print(f'EXECUTABLE BUILD {time.monotonic()-start:.3f}s',flush=True)

def unpack():
    (work/'cert').mkdir(exist_ok=True,parents=True)
    for line in P('certificates/SHA256SUMS').read_text().splitlines():
        sha,name=line.split()
        if not re.fullmatch(r'\d\d.bin',name): raise ValueError(name)
        d=lzma.decompress((P('certificates')/(name+'.xz')).read_bytes())
        if hashlib.sha256(d).hexdigest()!=sha: raise ValueError(name)
        (work/'cert'/name).write_bytes(d)
    if len(list((work/'cert').glob('??.bin')))!=82: raise ValueError('wrong certificate count')
    print('82 decompressed certificate streams verified')

def controls():
    small=work/'Negative.lean'
    def test(src,fail,expected):
        small.write_text(src,encoding='utf-8')
        out=run(['lean','-j1',small],failure=fail)
        if expected not in out: raise ValueError(out[:2000])
        print('EXPECTED REJECTION' if fail else 'ACCEPTED',expected)
    good='import A18.Lower\nopen A18\nexample : ∃ C : Code, Valid C ∧ C.length = 69 := lower\n'
    test(good,False,'')
    test(good.replace('= 69','= 68'),True,'List.length C = 68')
    good='import A18.Pilot02\nopen A18.Pilot02\nexample : ∃ B ∈ rows, G0.Perm B := by decide +kernel\n'
    test(good,False,'')
    test(good.replace('∈ rows,','∈ rows.tail,'),True,'rows.tail')
    small.unlink()

def execute(mode,jobs):
    start=time.monotonic()
    cmd=work/'RunChecks'
    if mode=='maps':
        print(run([cmd,'maps']),end='')
    elif mode=='drop':
        out=run([cmd,'drop','2'],failure=True)
        if 'drop rejected for class 2' not in out: raise ValueError(out)
        print('One row removed from class 02. Rejected by exhaustive.')
    else:
        def one(i):
            t=time.monotonic()
            msg=run([cmd,mode,str(i)]).strip()
            m=re.fullmatch(fr'{mode} {i} (\d+) accepted',msg)
            if not m: raise ValueError(msg)
            print(msg,f'{time.monotonic()-t:.3f}s',flush=True)
            return int(m[1])
        with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
            n=sum(pool.map(one,range(82)))
        if n!=681509: raise ValueError(n)
        print(f'{mode} 82 classes {n} rows')
    print(f'EXECUTION {time.monotonic()-start:.3f}s',flush=True)
    print('Compiled execution only. This log is not a Lean theorem.')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action',choices=['build','tools','unpack','controls','maps','fast','search','both','drop'])
    ap.add_argument('-j',type=int,default=2)
    a=ap.parse_args()
    if a.action=='build': build(a.j)
    elif a.action=='tools': tools()
    elif a.action=='unpack': unpack()
    elif a.action=='controls': controls()
    else: execute(a.action,a.j)
