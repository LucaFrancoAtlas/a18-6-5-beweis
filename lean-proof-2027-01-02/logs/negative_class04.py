"""Rejection tests on class 04. Every change below must make Lean refuse the file."""
import re,subprocess,os
from pathlib import Path
d=Path('neg');env=dict(os.environ,LEAN_PATH='neg:done:o:../build/work/olean')
def lean(name,src):
    (d/f'{name}.lean').write_text(src)
    p=subprocess.run(['lean','-j1','-s','1000000',f'neg/{name}.lean'],env=env,text=True,capture_output=True)
    return p.returncode,(p.stdout+p.stderr)[:150].replace('\n',' ')
u=(d/'C04U0.lean').read_text()
one=u[:u.index('noncomputable def m1 ')]+'end Packed.C04\n' if 'noncomputable def m1 ' in u else u
print('unchanged unit      ',lean('N0',one)[0])
# one weight lowered
m=re.search(r'theorem u0',one);z=one.index('def z0');h=re.compile(r'0x([0-9a-f]+)');x=h.search(one,one.index('[',z));v=int(x[1],16)
def refuted(src):
    i=src.index('theorem u0');j=src.index('(show walk',i);k=src.index('= true by decide +kernel)',j)
    return src[:i]+'theorem refused : '+src[j+6:k]+'= false := by decide +kernel\n'+src[k+len('= true by decide +kernel)'):]
p=next(p for p in range(0,105) if v>>(4*p)&15);w=v-(1<<(4*p))
print('weight lowered      ','kernel proves the check is false' if lean('N1',refuted(one[:x.start()]+hex(w)+one[x.end():]))[0]==0 else 'UNEXPECTED')
# one branch of the tree removed: fewer start records than the root needs
r=(d/'C04.lean').read_text()
mm=re.search(r"def m0 : List Nat := \[(0x[0-9a-f]+)",one)
print('start record altered',lean('N2',one.replace(mm[1],hex(int(mm[1],16)^(1<<300)),1).replace('end Packed.C04','example : m0 = C04.m0 := rfl\nend Packed.C04')))
# tree code: one leaf byte turned into the other kind
c=re.search(r'\(unitK T z0 [^)]*\) (\d+) (0x[0-9a-f]+)',one);cv=int(c[2],16);bs=cv.to_bytes((cv.bit_length()+7)//8,'little')
i=next(i for i,b in enumerate(bs) if b==0);b2=bytes(bs[:i])+b'\x01'+bytes(bs[i+1:])
print('open leaf hidden    ','kernel proves the check is false' if lean('N3',refuted(one.replace(c[2],hex(int.from_bytes(b2,'little')),1)))[0]==0 else 'UNEXPECTED')
# listed block removed from the table
t=(d/'C04T.lean').read_text();i=t.index('⟨5,');j=t.index('⟨6,')
print('block missing       ',lean('N4',t[:i]+t[j:]))
# residual word removed
i=t.index('S0 : List SRow := [\n')+len('S0 : List SRow := [\n');j=t.index('⟨',i+1)
print('word missing        ',lean('N5',t[:i]+t[j:]))
