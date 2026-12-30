"""Enumerate the two normalized margins and the 2^16 possible interiors independently."""
from itertools import permutations
from collections import Counter
import sys
from cross_base import grids_input
def canonical(M):
    def code(rows):
        cols=[tuple(M[r][c] for r in rows) for c in range(5)]
        return (cols[0],*sorted(cols[1:]))
    return min(code((0,)+tail) for tail in permutations(range(1,5)))
def enum():
    for corner in [0,1]:
        # Low row/column first, ones left/top aligned among the other four.
        margin=[corner]+[int(i<2-corner) for i in range(4)]
        for mask in range(1<<16):
            if any(((mask>>(4*k))&15).bit_count()!=3-margin[k+1] for k in range(4)): continue
            M=[margin]+[[margin[k+1]]+[(mask>>(4*k+j))&1 for j in range(4)] for k in range(4)]
            if any(sum(r[c] for r in M)!=3 for c in range(1,5)):continue
            yield canonical(M)
def code_grid(g):
    M=[[int(bool(r&c)) for c in g[5:]] for r in g[:5]]
    low=next(j for j in range(5) if sum(r[j] for r in M)==2)
    assert list(map(sum,M))==[2,3,3,3,3]
    assert sorted(map(sum,zip(*M)))==[2,3,3,3,3]
    return canonical([[r[low]]+r[:low]+r[low+1:] for r in M])
if __name__=="__main__":
    counts=Counter(enum())
    known=grids_input(sys.argv[1])
    keys=[code_grid(g) for g in known.values()]
    assert len(keys)==len(counts)==7 and set(keys)==counts.keys()
    print("Normalized matrices",sum(counts.values()),"classes",len(keys),"counts in grid order",[counts[k] for k in keys])
