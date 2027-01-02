"""Mutation checks for the aggregate and the real enumeration in class 02.
Run after stages.py all. The original source and its objects are never changed.
"""
import os,re,subprocess
from pathlib import Path as P
from stages import root,common,objects

def indices(k,n):
    raw=n.to_bytes((n.bit_length()+7)//8,'little')+bytes(16)
    def walk(k,j):
        if k==0:
            yield int.from_bytes(raw[j:j+2],'little')
        elif raw[j]:
            skip=int.from_bytes(raw[j+2:j+5],'little')
            yield from walk(k-1,j+5)
            yield from walk(k,j+5+skip//8)
    yield from walk(k,0)

def affected():
    for src in sorted((root/'PC').glob('PC02Unit*.lean')):
        for k,code in re.findall(r'PC.Covered C pick (\d+) .*? := .eval \d+ (0x[0-9a-f]+)',src.read_text()):
            if 0 in indices(int(k),int(code,16)):
                return src
    raise RuntimeError('No check of index 0 found')

def controls(search):
    wd=root/'work'/'mutations'
    wd.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,search)))
    def run_standalone(code,fail,word):
        f=wd/'Test.lean'
        f.write_text(code,encoding='utf-8')
        p=subprocess.run(['lean','-j1','-s','65536','-M','3200',f.name],env=env,cwd=wd,
                         text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if (p.returncode!=0)!=fail or word not in p.stdout or 'sorry' in p.stdout:
            raise RuntimeError(p.stdout[:1200])
        print('EXPECTED REJECTION' if fail else 'ACCEPTED',word,flush=True)
        if fail:
            print(next(line[:180] for line in p.stdout.splitlines() if 'error' in line),flush=True)
        f.unlink()
    src=affected()
    print('Tree unit',src.name,flush=True)
    txt=src.read_text()
    run_standalone(txt,False,'depends on axioms')
    altered=txt.replace('PC.Covered C pick ', 'PC.Covered C (PC.lookup A18.Pilot02.rows.tail A18.Pilot02.G1) ')
    if altered==txt: raise RuntimeError('mutation did not occur')
    run_standalone(altered,True,'is false')

def numeric(search):
    wd=root/'work'/'mutations'
    wd.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,search)))
    good='import PartnerStage\nopen A18\nexample (h : Remainder) : A_18_6_5 = 69 := value_with_remainder h\n'
    for k in (69,68):
        f=wd/'Value.lean'
        f.write_text(good.replace('= 69','= '+str(k)))
        p=subprocess.run(['lean','-j1',f.name],env=env,cwd=wd,text=True,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if (p.returncode==0)!=(k==69) or (k==68 and '= 68' not in p.stdout):
            raise RuntimeError(p.stdout[:1200])
        print('ACCEPTED' if k==69 else 'EXPECTED REJECTION',k,flush=True)
        if k==68: print(p.stdout.strip())
        f.unlink()

if __name__=='__main__':
    controls([objects,common])
    numeric([objects,common])
