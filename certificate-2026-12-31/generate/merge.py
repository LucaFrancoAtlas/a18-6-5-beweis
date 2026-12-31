"""Untrusted: add weighted certificates for cases the colouring heuristic missed. usage: merge.py CLASS..."""
import sys,json,subprocess,warnings; warnings.filterwarnings('ignore')
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from multiprocessing import Pool
W=[w for w in range(65536) if w.bit_count()==5]; T=[7<<3*i for i in range(5)]
classes=[list(map(int,l.split()))[:15] for l in open('classes.txt')]
def maximal(N,P,X,path):
    if not P and not X: yield path; return
    piv=max(P|X,key=lambda j:len(N[j]&P))
    for j in sorted(P-N[piv]):
        yield from maximal(N,P&N[j],X&N[j],path+[j]); P.remove(j); X.add(j)
def pool(c,g): fix=classes[c]+g; return [w for w in W if all((w&f).bit_count()<=2 for f in fix) and all(w&t!=t for t in T)]
def solve(a):
    c,i,g=a; p=pool(c,g); n=len(p)
    N=[{k for k,y in enumerate(p) if k!=j and (x&y).bit_count()>=3} for j,x in enumerate(p)]
    gs=list(maximal(N,set(range(n)),set(),[]))
    r,k=zip(*((x,j) for j,q in enumerate(gs) for x in q))
    M=csc_matrix((np.ones(len(r)),(r,k)),shape=(n,len(gs)))
    lp=linprog(np.ones(len(gs)),-M,-np.ones(n),method='highs-ds')
    for s in list(range(1,61))+[100,1000,10000,100000]:
        q=np.rint(lp.x*s).astype(int)
        if int(q.sum())<35*int(min(M@q)):
            o=b'\xff'; nz=np.flatnonzero(q); o+=len(nz).to_bytes(2,'little')
            for j in nz: o+=int(q[j]).to_bytes(4,'little')+bytes([len(gs[j])])+b''.join(x.to_bytes(2,'little') for x in gs[j])
            return c,i,n,o,lp.fun
    return c,i,n,None,lp.fun
if __name__=='__main__':
    hard={}; 
    for fn in ('f0.txt','f1.txt'):
        c=None
        for l in open(fn):
            if l.startswith('class'): c=int(l.split()[1]); hard[c]=[]
            elif 'HARD' in l: hard[c]=list(map(int,l.split()[1:]))
    todo=[c for c in map(int,sys.argv[1:]) if c in hard] if len(sys.argv)>1 else sorted(hard)
    keys=[f'{c}:{i}' for c in todo for i in hard[c]]
    ps=[subprocess.Popen(['./dump',str(k),'2',*keys],stdout=open(f'd{k}.txt','w')) for k in (0,1)]
    assert all(p.wait()==0 for p in ps)
    jobs=[]
    for k in (0,1):
        for l in open(f'd{k}.txt'): v=list(map(int,l.split())); jobs.append((v[0],v[1],v[2:]))
    assert len(jobs)==len(keys); print('dumped',len(jobs),flush=True)
    with Pool(2) as P, open('hard.jsonl','w') as f:
        for c,i,n,o,v in P.imap_unordered(solve,jobs,4):
            f.write(json.dumps([c,i,n,o.hex() if o else None,v])+'\n'); f.flush()
    print('done',flush=True)
