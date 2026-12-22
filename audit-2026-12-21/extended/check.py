"""Portable per-root front end. One line per completed root, no cache."""
from pathlib import Path
import argparse, csv, hashlib, io, json, os, subprocess, zipfile
from concurrent.futures import ThreadPoolExecutor

D = Path(__file__).resolve().parent
assert __debug__
archive = (D.parent / 'source70.zip').read_bytes()
assert hashlib.sha256(archive).hexdigest() == 'd9f4d9e00b9352b04532f634be6ed8a4fe145255634e9cbc809503e0e8eaa250'
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    roots = {'-'.join(x.split()[:2]): x for x in z.read('allroots').decode().splitlines() if x.strip()}
    refs = {x['type']+'-'+x['branch']: x for x in csv.DictReader(io.StringIO(z.read('counts.csv').decode()))}
old = {r[0]:r for r in json.loads((D.parent/'result70.json').read_text())['results']}
expected = json.loads((D/'third_counts.json').read_text())
assert len(roots)==65 and roots.keys()==refs.keys()==old.keys()==expected.keys()
parser = argparse.ArgumentParser()
parser.add_argument('root', choices=['all',*roots])
parser.add_argument('--terminal',action='store_true')
parser.add_argument('--jobs',type=int,default=1)
args = parser.parse_args()
exe = D / (('terminal' if args.terminal else 'third') + ('.exe' if os.name=='nt' else ''))
if args.terminal:
    assert subprocess.check_output([exe,'test']).strip()==b'CONTROL PASS 120'

def check(k):
    ref = refs[k]
    row = expected[k]
    for direction in ([0] if args.terminal else [0,1]):
        total=int(ref['second'])
        text=subprocess.check_output([exe],input=f'70 0 {total} {direction} '+roots[k]+'\n',text=True)
        if 'FOUND' in text: raise RuntimeError((k,text))
        v=text.split()
        assert len(v)==14 and v[4]=='DONE',(k,text)
        skip,accepted,h,limited,t,b,K,n,count,kept,ext,nodes,sig=map(int,v[:4]+v[5:])
        assert f'{t}-{b}'==k and K==int(ref['K']) and total==n==count
        assert [n,kept,limited,str(sig)]==[old[k][i] for i in [1,2,3,6]]
        assert [ext,skip,accepted,str(h)]==[row[i] for i in ['all16','exception','passedK','signature']]
        assert ext-(skip if ref['method']=='full' else 0)==int(ref['third_options'])
    print(k,'PASS',ext,'options',nodes,'terminal nodes',flush=True)

with ThreadPoolExecutor(args.jobs) as pool:
    list(pool.map(check, roots if args.root=='all' else [args.root]))
