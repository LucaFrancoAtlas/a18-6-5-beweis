"""Rebuild the blocked CNF, pin both files and replay using Lean 4.19."""
from links import *
import base64,subprocess
links=json.loads((P/'links.json').read_text())
assert len(links)==6 and all(compatible(l) for l in links)
# Partner 15 is the only one absent from the five blocks containing X,Y.
assert {j for j in range(18) if any(w&Y and w&(1<<j) for w in F)}==set(range(18))-{15}
U={a|b for a,b in it.combinations(B[:15],2)}-{p for w in F if w&Y for p in pairs(w^Y)}
V=[Y|sum(q) for q in it.combinations(B[:15],4) if fits(Y|sum(q),F)]
assert len(U)==90
C=[]
for p in sorted(U):
 ids=[i for i,w in enumerate(V,1) if w&p==p]
 C.append(ids)
 C.extend([-i,-j] for i,j in it.combinations(ids,2))
for l in links:
 assert l[:20]==F and len(l)==35
 chosen={V.index(w)+1 for w in l[20:]}
 assert len(chosen)==15 and all(any((abs(i) in chosen)==(i>0) for i in clause) for clause in C)
 C.append(sorted(-i for i in chosen))
cnf=P/'remaining.cnf'
proof=P/'remaining.lrat'
cnf.write_text(f'p cnf {len(V)} {len(C)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in C),encoding='ascii',newline='\n')
proof.write_bytes(base64.b64decode((P/'remaining.lrat.b64').read_bytes()))
checks=json.loads((P/'certificate.json').read_text())['hashes']
for path in (proof,cnf,P/'links.json'):
    assert hashlib.sha256(path.read_bytes()).hexdigest()==checks[path.name]
out=subprocess.run(['lean','--run',str(P.parent/'CheckLRAT.lean'),str(cnf),str(proof)],capture_output=True,check=True)
assert b'LEAN_LRAT_VERIFIED' in out.stdout.splitlines()
print('LEAN_LRAT_VERIFIED: blocked exact-cover instance for 23-0')
