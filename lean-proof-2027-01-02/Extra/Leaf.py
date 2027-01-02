"""Emit a kernel-checkable Lean file for one plain or weighted row.
Run from the root of the package after loading the original data.
The external decoder supplies witnesses only. Lean rebuilds both pools.
"""
import argparse
import lzma
from pathlib import Path
import struct

def cells(k):
    F = list(map(int, Path('classes.txt').read_text().splitlines()[k].split()))
    common = [7 << (3*i) for i in range(5)]
    def fits(w,W):
        return all((w & b).bit_count() <= 2 for b in W)
    base = [w for w in range(65536) if w.bit_count()==5 and fits(w,F+common)]
    partner = Path(f'links/{k:02}.links').read_bytes()
    data = lzma.decompress(Path(f'certificates/{k:02}.bin.xz').read_bytes())
    pos=0
    for i,r in enumerate(struct.iter_unpack('<15H', partner)):
        G = list(r)
        pool = [w for w in base if fits(w,G)]
        if data[pos]==255:
            size = int.from_bytes(data[pos+1:pos+3], 'little')
            pos+=3
            groups=[]
            for j in range(size):
                cost,n=struct.unpack_from('<IB',data,pos)
                pos+=5
                group=[pool[t] for t in struct.unpack_from(f'<{n}H',data,pos)]
                pos+=2*n
                groups.append((cost,group))
            unit = min(sum(k for k,g in groups if w in g) for w in pool)
            if unit < 1:
                raise ValueError('uncovered word')
        else:
            colors=data[pos:pos+len(pool)]
            groups=[[w for w,c in zip(pool, colors) if c==a] for a in sorted(set(colors))]
            unit=None
            pos+=len(pool)
        yield i,F,G,base,pool,groups,unit
    if pos!=len(data):
        raise ValueError('unread bytes')

def leaf(k, n):
    for i,F,G,base,pool,groups,unit in cells(k):
        if i!=n:
            continue
        print('import A18.Rows')
        print(f'namespace A18.Leaf{k:02}x{i}')
        print('open GroupBound\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192')
        print(f'def F : Code := {F}\ndef G : Code := {G}')
        print(f'def pool0 : Code := {base}\ndef pool1 : Code := {pool}')
        print('theorem listed_class : F ∈ classes := by decide +kernel')
        print('theorem is_partner : Partners F G := partner_sound (by decide +kernel)')
        print('theorem base_eq : base F = pool0 := by decide +kernel')
        print('theorem pool_eq : candidates F G = pool1 := by\n  unfold candidates\n  rw [base_eq]\n  decide +kernel')
        if unit is None:
            print(f'def groups : List Code := {groups}')
            print('theorem accept : plain pool1 groups = true := by decide +kernel')
            print('theorem cert : Certified F G := plain_cell pool_eq accept')
        else:
            print(f'def witness : Cert := ⟨{unit}, {groups}⟩')
            print('theorem accept : closedFast pool1 witness = true := by decide +kernel')
            print('theorem cert : Certified F G := weighted_cell pool_eq accept')
        print('theorem exclude (S : Code) : ¬ Residual F G S := cert.exclude S')
        print(f'#print axioms exclude\nend A18.Leaf{k:02}x{i}')
        return
    raise IndexError('missing row')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('class_id',type=int)
    ap.add_argument('row',type=int)
    opts=ap.parse_args()
    leaf(opts.class_id,opts.row)
