from pathlib import Path
import hashlib,itertools
from itertools import combinations
from zipfile import ZipFile
P=Path(__file__).resolve().parent
archive=P/'source70.zip'
if hashlib.sha256(archive.read_bytes()).hexdigest()!='d9f4d9e00b9352b04532f634be6ed8a4fe145255634e9cbc809503e0e8eaa250':
    raise ValueError('Unexpected archive')
with ZipFile(archive) as z:
    source=z.read('r1_certificate.py')
ns={'__name__':'r1_reference'}
exec(compile(source,'r1_certificate.py','exec'),ns)
assert __debug__ and ns['check_types']()==22
def tree(xs,op):
    if len(xs)==1:return xs[0]
    m=len(xs)//2
    return '('+tree(xs[:m],op)+' '+op+' '+tree(xs[m:],op)+')'
for j in (1,2):
    b,_=ns['graph'](ns['TYPES'][j-1])
    assert len(b)==(96,95)[j-1]
    n=len(b)
    conflict=[(i,k) for i,k in itertools.combinations(range(n),2) if len(set(b[i])&set(b[k]))>1]
    logic=tree([f'!(x.getLsbD {i} && x.getLsbD {k})' for i,k in conflict],'&&')
    count=tree([f'(if x.getLsbD {i} then (1 : BitVec 7) else 0)' for i in range(n)],'+')
    s=f'''import Std.Tactic.BVDecide
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The conflict expression uses exactly the pairs of candidate words sharing two points.
def compatible (x : BitVec {n}) : Bool :=
  {logic}

-- Seven bits suffice: the exact sum lies between 0 and {n}.
def countSelected (x : BitVec {n}) : BitVec 7 :=
  {count}

theorem r1_type{j}_no_ten (x : BitVec {n}) (h : compatible x = true) :
    countSelected x < 10 := by
  unfold compatible at h
  unfold countSelected
  bv_decide? (config := {{ timeout := 180 }})

#print axioms r1_type{j}_no_ten
'''
    path=P/f'R1Formal{j}.lean'
    raw=s.encode('utf-8')
    if path.exists() and path.read_bytes()!=raw:
        raise FileExistsError(path)
    if not path.exists():
        path.write_bytes(raw)
    print(hashlib.sha256(raw).hexdigest())
    print(j,n,len(conflict))
