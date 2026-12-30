"""Recompute the local and global proof. Only --full performs a global rerun."""
import argparse, csv, hashlib, itertools, subprocess, concurrent.futures, tempfile, shutil
from pathlib import Path
src=Path(__file__).resolve().parent
def require(test, label):
    if not test: raise ValueError(label)
def ints(s):
    return tuple(map(int,s.split()))
def validate(s):
    fields=s.strip().split()
    require(fields[0]=='WITNESS' and len(fields)==70,'wrong witness length')
    words=[int(w) for w in fields[1:]]
    require(all(0<w<2**18 and w.bit_count()==5 for w in words),'word range')
    require(len({tr for w in words for tr in itertools.combinations([p for p in range(18) if w>>p&1],3)})==690,'triples')
    require(min((x^y).bit_count() for x,y in itertools.combinations(words,2))>=6,'distance')
    print('69 verified, degrees',sorted(sum(w>>p&1 for w in words) for p in range(18)))
def readtable(file):
    rows=[ints(row) for row in (src/file).read_text().splitlines()]
    require(len(rows)==len(set(r[:2] for r in rows))==65,file)
    return {r[:2]:r for r in rows}
def run(cmd,code=0):
    p=subprocess.run(cmd,cwd=work,capture_output=True,text=True)
    require(p.returncode==code,(cmd,p.returncode,p.stdout,p.stderr))
    return p.stdout
def compile_file(name):
    run(['g++','-std=c++17','-O3','-march=native',str(src/(name+'.cpp')),'-o',str(work/name)])
def rerun(k):
    t,b=map(str,k)
    for name in programs:
        actual=ints(run([str(work/name),'roots',t,b]))
        require(actual==records[name][k],(name,k,actual))
    return k
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true')
    p.add_argument('--both',action='store_true')
    p.add_argument('--jobs',type=int,default=4)
    arg=p.parse_args()
    require(not arg.both or arg.full,'--both requires --full')
    for s in (src/'SHA256SUMS').read_text().splitlines():
        h,f=s.split(maxsplit=1)
        require(hashlib.sha256((src/f).read_bytes()).hexdigest()==h,f)
    validate((src/'witness').read_text())
    roots=readtable('roots')
    masks=readtable('masks')
    records={name:readtable(name+'.txt') for name in ['main','alternate']}
    with (src/'old.csv').open() as f:
        old={(int(r['type']),int(r['branch'])):r for r in csv.DictReader(f)}
    keep=[]
    for k,row in roots.items():
        require(len(row)==18,k)
        d=sorted(5-int(j<15)-sum(w>>j&1 for w in row[3:]) for j in range(16))
        d=[x for x in d if x]
        require(sum(d)==5 and min(d)>0,k)
        if len(d)>3 or d==[1,2,2]:keep.append(k)
        a,b=records['main'][k],records['alternate'][k]
        require(len(a)==len(b)==18 and a[:9]==b[:9] and a[2]==len(d),k)
        r=old[k]
        require(tuple(int(r[c]) for c in ('K','second','retained'))==a[2:5],k)
        require(a[5]<=int(r['third_options']) and (masks[k][2] or a[5]==int(r['third_options'])),k)
    require(len(keep)==56 and {t for t,b in roots if (t,b) not in keep}=={17,20,21,22,23},'K221')
    for name,rows in records.items():
        print('archived',name,'sums, fields 4..15',*[sum(r[i] for r in rows.values()) for i in range(3,15)])
    with tempfile.TemporaryDirectory() as d:
        work=Path(d)
        shutil.copy(src/'roots',work/'roots')
        compile_file('check2')
        result=run(['./check2','roots'])
        require(result==(src/'masks').read_text(),'recomputed masks differ')
        (work/'masks').write_text(result)
        compile_file('pairs')
        print(run(['./pairs']).strip())
        print(run(['python3',str(src/'table.py')]).strip())
        print(run(['python3',str(src/'test_kernels.py'),str(src/'main.cpp')]).strip())
        compile_file('main')
        validate(run(['./main','roots','8','0','69'],42))
        if arg.full:
            programs=['main']
            if arg.both:
                compile_file('alternate')
                programs.append('alternate')
            with concurrent.futures.ThreadPoolExecutor(arg.jobs) as pool:
                for i,k in enumerate(pool.map(rerun,roots),1):
                    print(i,k,'ok',flush=True)
            print('RECOMPUTED 65/65',programs)
        else:
            print('Local checks and positive control passed. No global exclusion recomputed. Use --full --both.')
