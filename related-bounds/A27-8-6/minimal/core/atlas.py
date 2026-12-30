"""Plan a local proof search for triple packings. Exact arithmetic only.

Prerequisite: each link has at most D=q(q+1) blocks. For the built-in
instances this is justified in the accompanying note. A proposed cap is
a hypothesis until it is proved for every link of the given size.
"""
from fractions import Fraction as Q
from math import comb
import argparse

def plan(q,t,caps):
    if q<4 or t<0 or t>q*(q*q+2):
        raise ValueError('q >= 4 and 0 <= t <= q(q^2+2) required')
    n=q*q+2
    D=q*(q+1)
    sum_e=(q+1)*t
    if sum_e>120:
        raise ValueError('this near-equality planner supports total link deficit up to 120')
    if any(e<0 or e>D or a<0 for e,a in caps.items()):raise ValueError('bad cap')
    # Units of 1/2. Local score is 2*a-x. Ignoring x>=0 gives 2*a.
    bounds=[min(q*(q-1-e),2*caps.get(e,comb(n,2))) for e in range(min(sum_e,D)+1)]
    # Maximize the additive upper bound over all possible lists of link deficits.
    dp={0:(0,())}
    for _ in range(n):
        nxt={}
        for i,(score,path) in dp.items():
            for e in range(min(len(bounds),sum_e-i+1)):
                candidate=score+bounds[e]
                if i+e not in nxt or candidate>nxt[i+e][0]:
                    nxt[i+e]=(candidate,path+(e,))
        dp=nxt
    upper,path=dp[sum_e]
    b=n*q-t
    F=comb(n,3)-b*comb(q+1,3)
    delta=comb(n,2)*(q+1)-b*comb(q+1,2)
    return 2*F-q*delta,Q(upper,2),sorted((e for e in path if e),reverse=True)

def show(q,t,caps,tag):
    lo,hi,path=plan(q,t,caps)
    target=q*(q*q+2)-t
    print(tag,'q',q,'blocks',target,'caps',caps)
    print(' required >=',lo,'allowed <=',hi,'worst nonzero deficits',path)
    print(' EXCLUDED given the inputs' if lo>hi else ' OPEN under this inequality')

def demo():
    for t,caps,expected in [(0,{0:0},True),(1,{0:0,1:1,2:3},True),
                             (1,{0:0,1:1,2:4},False),(2,{0:0,1:1,2:3},False)]:
        lo,hi,path=plan(5,t,caps)
        assert (lo>hi)==expected
        show(5,t,caps,'weakened control' if caps.get(2)==4 else 'note')
    for q in (6,7):
        cap=(q*(q-3)-1)//6
        show(q,0,{0:cap},'UNPROVED local target')
        assert plan(q,0,{0:cap})[0]>plan(q,0,{0:cap})[1]
        assert plan(q,0,{0:cap+1})[0]<=plan(q,0,{0:cap+1})[1]
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--q',type=int)
    p.add_argument('--t',type=int,default=0,help='number below q(q^2+2)')
    p.add_argument('--caps',nargs='*',type=int,default=[],help='bounds for a at e=0,1,...')
    args=p.parse_args()
    if args.q is None:demo()
    else:show(args.q,args.t,dict(enumerate(args.caps)),'CONDITIONAL')
