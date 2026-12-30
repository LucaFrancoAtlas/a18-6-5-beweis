"""Small checks connecting the group actions, generation totals, joins and closures."""
from pathlib import Path
import sys
assert sys.argv[1:] in ([],["--summaries"])
assert __debug__
def rows(f):
    for line in Path(f).read_text().splitlines():
        if not line.startswith("open"):
            yield tuple(map(int,line.split()))
summary=list(rows("rows.txt"))
assert len(summary)==60
allp=allc=opens=0
for t in range(5):
    head,*table=rows('case'+str(t))
    i,y,z,g,swap=head
    assert (i,g)==(t,[4,3,4,36,36][t])
    G=table[:g]
    assert len(set(G))==g
    identity=tuple(range(18))
    assert identity in G
    fixed=max(sum(j==k for j,k in enumerate(p)) for p in G if p!=identity)
    assert fixed<3
    for v in summary:
        if v[0]==t: assert g*v[12]==36*v[11]
    J=list(rows('join%d.txt'%t))
    E=list(rows('end%d.txt'%t))
    assert len(J)==len(E)==3
    tot=0
    for a,b,d in zip(J,E,range(4,7),strict=True):
        assert a[:2]==b[:2]==(t,d)
        assert a[-1]==b[3]==sum(b[-4:])
        allc+=a[-2]
        tot+=a[-1]
        opens+=b[-1]
    if not sys.argv[1:]: assert Path('pairs'+str(t)).stat().st_size==88*tot
    allp+=tot
    print(t, g, fixed, tot)
assert (allc,allp,opens)==(147643418,143012,7)
assert len(list(rows('last.txt')))==opens
print('Comparisons, pairs, final branches',allc,allp,opens)
