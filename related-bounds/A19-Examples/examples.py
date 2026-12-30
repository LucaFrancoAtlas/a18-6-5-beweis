"""Check the supplied 91 examples directly from CSV in Python 3.10+."""
from pathlib import Path
from itertools import combinations as combinations
import csv
assert __debug__
points=range(19)
def verify(blocks):
    assert len(blocks)==71
    assert all(len(b)==5 and len(set(b))==5 and 0<=min(b)<=max(b)<19 for b in blocks)
    assert all(len(set(q)&set(p))<=2 for p,q in combinations(blocks,2))
    hits=[{i for i,b in enumerate(blocks) if j in b} for j in points]
    deg=list(map(len,hits))
    assert max(deg)==22
    pair=lambda i,j:len(hits[i]&hits[j])
    assert any(deg[j]==deg[k]==21 and pair(j,k)==2 for j,k in combinations(points,2))
    labels=deg
    for _ in range(2):
        labels=[(labels[j],tuple(sorted((pair(j,k),labels[k]) for k in points if k!=j))) for j in points]
    return tuple(sorted(labels))
def read():
    result=[[] for i in range(91)]
    with (Path(__file__).parent/'base/two19/examples.csv').open() as f:
        rows=csv.reader(f)
        assert next(rows)==['typ','block','p1','p2','p3','p4','p5']
        for fields in rows:
            i,j,*block=map(int,fields)
            assert 0<=i<91 and j==1+len(result[i])
            result[i].append(tuple(block))
    return result
def main():
    data=read()
    assert len(set(map(verify,data)))==91
    first=data[0]
    for bad in (first[1:],first[:-1]+first[:1],first[:-1]+[(0,1,2,3,19)]):
        try: verify(bad)
        except AssertionError: pass
        else: raise ValueError('invalid input accepted')
    print('91 distinct conditional examples of size 71, three negative controls passed.')
if __name__=='__main__':main()
