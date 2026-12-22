"""Re-solve the residual pair partitions without CNF, SAT or a proof archive."""
import itertools as it, json, hashlib, sys, zipfile
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
P=Path(__file__).resolve().parent
assert __debug__
Z=zipfile.ZipFile(P/'source71.zip')
def data(name):
    key,=[x for x in Z.namelist() if x.endswith('/'+name+'.json')]
    return json.loads(Z.read(key))
G=data('restgraphen')
V=range(1,18)
def pairs(q):return set(it.combinations(sorted(q),2))
U=pairs(V)
Q=[(q,pairs(q)) for q in it.combinations(V,4)]
def solve(edges,quads):
    idx={e:i for i,e in enumerate(sorted(edges))}
    rows=[(q,sum(1<<idx[e] for e in ps)) for q,ps in quads if ps<=edges]
    by=[0]*len(edges)
    for i,(q,m) in enumerate(rows):
        for e in pairs(q):by[idx[e]]|=1<<i
    conflict=[]
    for q,m in rows:
        mask=0
        for e in pairs(q):mask|=by[idx[e]]
        conflict.append(mask)
    nodes=0
    def search(left,allowed):
        nonlocal nodes
        nodes+=1
        if not left:return []
        scan=left
        best=len(rows)+1
        while scan:
            bit=scan&-scan
            scan-=bit
            opts=by[bit.bit_length()-1]&allowed
            n=opts.bit_count()
            if n==0:return None
            if n<best:
                best=n
                choices=opts
                if n==1:break
        while choices:
            bit=choices&-choices
            choices-=bit
            i=bit.bit_length()-1
            rest=search(left^rows[i][1],allowed&~conflict[i])
            if rest is not None:return [rows[i][0]]+rest
        return None
    return search((1<<len(edges))-1,(1<<len(rows))-1),nodes

def run(t):
    stars=data('stern_'+str(t))['sterne']
    L={tuple(sorted(e)) for e in G[t][1]}
    assert len(L)==16 and L<=U
    possible=[(q,p) for q,p in Q if p.isdisjoint(L)]
    h=hashlib.sha256()
    nodes=0
    for i,star in enumerate(stars):
        E=U-L
        assert len(star)==5
        for q in star:
            ps=pairs(q)
            assert len(ps)==6 and ps<=E
            E=E-ps
        assert len(E)==90
        witness,n=solve(E,possible)
        if witness is not None:raise RuntimeError((t,i,star,witness))
        h.update(f'{i}:{n}\n'.encode())
        nodes+=n
    return dict(type=t,cases=len(stars),nodes=nodes,trace=h.hexdigest())

if __name__=='__main__':
    assert solve(pairs(range(1,5)),Q)[0]==[(1,2,3,4)]
    assert solve({(1,2)},Q)[0] is None
    types=[]
    for t,(_,edges) in enumerate(G):
        high={i for i in V if sum(i in e for e in edges)>1}
        if 2*sum(set(e)<=high for e in edges)-len(high)>=5:types.append(t)
    assert len(types)==23
    with ProcessPoolExecutor(int(sys.argv[1]) if len(sys.argv)>1 else 2) as pool:
        results=[]
        for row in pool.map(run,types):
            results.append(row)
            print(row['type'],row['cases'],row['nodes'],flush=True)
    assert sum(r['cases'] for r in results)==39176
    (P/'cover71.json').write_text(json.dumps(results,indent=2)+'\n',encoding='ascii',newline='\n')
    print('PASS 39176',sum(r['nodes'] for r in results))
