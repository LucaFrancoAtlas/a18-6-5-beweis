from check import *
import io,contextlib
R=read('../a19/reps.txt')
S=read('short.tsv');L=read('long.tsv');T=read('triangles.tsv')
def rejected(name,s,l,t):
    try:
        with contextlib.redirect_stdout(io.StringIO()):audit(s,l,t,R)
    except AssertionError:print('Rejected',name);return
    raise AssertionError('Undetected mutation '+name)
assert T
rejected('one absent type',S,L[16:],T)
rejected('one missing triangle',S,L,T[1:])
rejected('duplicate triangle',S,L,T+T[:1])
bad=[r[:] for r in T];bad[0][4]=bad[0][5]
rejected('invalid fixed star',S,L,bad)
bad=[r[:] for r in L];bad[0][4]-=1
rejected('different short counts',S,bad,T)
