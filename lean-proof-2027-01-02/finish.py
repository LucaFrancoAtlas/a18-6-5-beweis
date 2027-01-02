"""Experimental continuation for the 81 untreated classes.

Requires the verified stages produced by stages.py. No external program
certifies a result. Only a successful Lean build can discharge a class.
The full build has NOT been run. Expect very high CPU and disk use.
"""
import argparse, subprocess, time
from pathlib import Path as P
from stages import root,objects,build,env
from PC.start import make_tree
from PC.leafgen import generate

work=root/'work'/'continuation'

def emit_class(i,exe):
    d=work/f'c{i:02}'
    d.mkdir(exist_ok=True,parents=True)
    leaves=[] if i==2 else generate(i,root,d)
    r,units,last=make_tree(i,root,d,exe)
    names=leaves+[r]+units+[last]
    return [d/(n+'.lean') for n in names]

def final_file():
    out=work/'Exact.lean'
    lines=['import ACMain']+[f'import PC{i:02}Full' for i in range(82)]
    lines+=['''namespace A18.Exact
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def AllClosed (rows : List Code) := ∀ F ∈ rows, ∀ G, Partners F G →
  ∃ B, G.Perm B ∧ Certified F B
theorem empty : AllClosed [] := by intro F h; contradiction
theorem step {F : Code} {fs : List Code}
    (h : ∀ G, Partners F G → ∃ B, G.Perm B ∧ Certified F B)
    (ht : AllClosed fs) : AllClosed (F::fs) := by
  intro R hr
  rcases List.mem_cons.mp hr with rfl | hm
  · exact h
  · exact ht R hm

theorem all_cases : AllClosed classes :=
  ''']
    term='empty'
    for i in reversed(range(82)):
        term=f'step PC{i:02}Cover.closed ({term})'
    lines[-1]+=term
    lines+=['''
theorem maximum : Maximum 69 := maximum_of classification_complete all_cases
theorem upper (B : List BinaryWord) (h : BinaryCode B) : B.length ≤ 69 :=
  maximum.2 B h
theorem exact_value : A_18_6_5 = 69 := (value_iff _).mpr maximum
#check upper
#print axioms upper
#check exact_value
#print axioms exact_value
end A18.Exact''']
    out.write_text('\n'.join(lines)+'\n',encoding='utf-8')
    return out

def negative():
    src=work/'False68.lean'
    good='import Exact\nexample : A18.A_18_6_5 = 69 := A18.Exact.exact_value\n'
    for code,success in [(good,True),(good.replace('= 69','= 68'),False)]:
        src.write_text(code,encoding='utf-8')
        p=subprocess.run(['lean',src.name],cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if (p.returncode==0)!=success or (not success and '= 68' not in p.stdout):
            raise RuntimeError(p.stdout)
    src.unlink()
    print('Exact theorem accepted for 69 and rejected for 68')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action',choices=['emit','class','combine','all'])
    ap.add_argument('index',nargs='?',type=int)
    ap.add_argument('-j',type=int,default=3)
    args=ap.parse_args()
    if args.j<1: ap.error('Use a positive number of workers')
    if args.action in ('emit','class') and args.index not in range(82):ap.error('need 0..81')
    work.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    exe=work/'tree'
    if args.action!='combine':
        subprocess.run(['g++','-std=c++17','-O3',str(root/'PC'/'tree.cpp'),'-o',str(exe)],check=True)
        for i in (range(82) if args.action=='all' else [args.index]):
            if i==2 and args.action=='all': continue
            files=emit_class(i,exe)
            if args.action!='emit':
                build(files,args.j)
    if args.action in ('combine','all'):
        need=['ACMain']+[f'PC{i:02}Full' for i in range(82)]
        absent=[name for name in need if not (objects/(name+'.olean')).exists()]
        if absent: raise SystemExit('Missing verified module(s): '+', '.join(absent))
        build([final_file()],1)
        negative()
    print(f'{args.action} {time.monotonic()-start:.3f}s')
