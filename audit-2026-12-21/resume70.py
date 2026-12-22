"""Resumable computational cross-check. No network access. Python 3.11+."""
from pathlib import Path
import os,json,hashlib,time,csv,io,zipfile,subprocess,sys,itertools,concurrent.futures,traceback
assert __debug__
P=Path(__file__).resolve().parent
D=P/'replay70';D.mkdir(exist_ok=True)
C=D/'chunks';C.mkdir(exist_ok=True)
exe=P/('search70.exe' if os.name=='nt' else 'search70')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(f,obj):
 tmp=f.with_suffix('.tmp')
 with tmp.open('w',encoding='utf-8',newline='\n') as o:
  json.dump(obj,o,sort_keys=True,indent=1);o.write('\n');o.flush();os.fsync(o.fileno())
 os.replace(tmp,f)
source=sha(P/'source70.zip')
assert source=='d9f4d9e00b9352b04532f634be6ed8a4fe145255634e9cbc809503e0e8eaa250'
identity=dict(input_sha256=source,engine_sha256=sha(P/'search70.c'),runner_sha256=sha(Path(__file__)),binary_sha256=sha(exe))
with zipfile.ZipFile(P/'source70.zip') as z:
 lines=z.read('allroots').decode().splitlines()
 roots={'-'.join(line.split()[:2]):line for line in lines if line.strip()}
 refs={a['type']+'-'+a['branch']:a for a in csv.DictReader(io.StringIO(z.read('counts.csv').decode()))}
 coverage=json.loads(z.read('coverage.json'))
 links=[{int(w)|(1<<17) for w in line.split()} for line in z.read('links.txt').decode().splitlines() if line.strip()]
assert len(roots)==len(lines)==65 and roots.keys()==refs.keys()==coverage.keys() and len(links)==23
assert sum(int(a['second']) for a in refs.values())==559659
assert sum(int(a['retained']) for a in refs.values())==320660
def validate(words,n):
 assert len(words)==len(set(words))==n and all(0<w<2**18 and w.bit_count()==5 for w in words)
 assert all((a&b).bit_count()<=2 for a,b in itertools.combinations(words,2))
partners=[set() for _ in links]
for k,line in roots.items():
 t,j,y,*m=map(int,line.split())
 fixed={(7<<(3*h))|196608 for h in range(5)}|{v|131072 for v in m}
 validate(fixed,20)
 for perm in coverage[k]:
  assert sorted(perm)==list(range(18)) and perm[17]==17
  assert {sum(1<<perm[i] for i in range(18) if w>>i&1) for w in fixed}==links[t-1]
  partners[t-1].add(perm[16])
assert min(map(len,partners))>=11 and sum(map(len,partners))==279
jobs=[]
for k in sorted(roots,key=lambda k:(k not in ['17-2','20-2'],int(refs[k]['second']))):
 total=int(refs[k]['second'])
 step=512 if k in ['17-2','20-2'] else 1536
 for lo in range(0,total,step):
  for direction in (0,1):jobs.append((k,lo,min(lo+step,total),direction))
def run(k,lo,hi,d,target):
 r=subprocess.run([str(exe)],input=f'{target} {lo} {hi} {d} '+roots[k]+'\n',text=True,capture_output=True,creationflags=(subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=='nt' else 0))
 if r.returncode:raise ValueError((k,r.returncode,r.stdout[:120],r.stderr[:120]))
 tok=r.stdout.split()
 if tok[0]=='FOUND':
  w=list(map(int,tok[1:]));validate(w,target)
  if target==70:
   write(D/('witness-'+k+'-'+str(lo)+'-'+str(d)+'.json'),dict(words=w,root=k,identity=identity))
   raise ValueError('70-word witness detected; stop for independent review')
  return w
 assert target==70 and tok[0]=='DONE' and len(tok)==10
 a,b,K,total,num,kept,ext,nodes,sig=map(int,tok[1:])
 assert f'{a}-{b}'==k and K==int(refs[k]['K']) and total==int(refs[k]['second']) and num==hi-lo and 0<=kept<=num
 return [kept,ext,nodes,sig]
def file(job):return C/('%s_%06d_%06d_%d.json'%job)
def checksum(data):return hashlib.sha256(json.dumps(data,sort_keys=True).encode()).hexdigest()
def checked(job):
 record=json.loads(file(job).read_text());v=record['data']
 assert checksum(v)==record['sha256'] and v['identity']==identity and v['range']==list(job)
 return v['counts']
def work(job):
 counts=run(*job,70)
 v=dict(identity=identity,range=list(job),counts=counts)
 write(file(job),dict(data=v,sha256=checksum(v)))
 return checked(job)
def finish(control):
 totals={k:[[0,0,0,0],[0,0,0,0]] for k in roots}
 for job in jobs:
  k,lo,hi,d=job
  for i,n in enumerate(checked(job)):totals[k][d][i]+=n
 result=[]
 for k,(a,b) in totals.items():
  a[3]%=2**64;b[3]%=2**64
  assert a[0]==b[0]==int(refs[k]['retained']) and a[1]==b[1] and a[3]==b[3],(k,a,b)
  result.append([k,int(refs[k]['second']),a[0],a[1],a[2],b[2],str(a[3])])
 return dict(status='COMPUTATIONAL_CROSSCHECK_COMPLETE',scope='No 70-word witness in the 65 supplied root cases under the stated reductions. No end-to-end Lean theorem or global UNSAT certificate. Both traversals share code.',identity=identity,control69=control,partners=279,roots=65,chunks=len(jobs),directions=2,columns=['root','second','retained','third_tested','terminal_nodes_forward','terminal_nodes_reverse','second_fingerprint_mod_2_64'],results=result)
def main():
 lock=(D/'running.lock').open('a+b')
 if os.name=='nt':
  import msvcrt
  lock.seek(0)
  try:msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
  except OSError:print('Already running');return
 if '--verify' in sys.argv:
  report=json.loads((D/'result70.json').read_text())
  validate(report['control69'],69)
  assert report==finish(report['control69'])
  print('VERIFIED',sha(D/'result70.json'));return
 if (D/'result70.json').exists() or list(D.glob('witness-*.json')):return
 if (D/'identity.json').exists():assert json.loads((D/'identity.json').read_text())==identity
 else:write(D/'identity.json',identity)
 pending=[]
 for job in jobs:
  if file(job).exists():checked(job)
  else:pending.append(job)
 n=len(jobs)-len(pending)
 def progress(state):
  write(D/'progress.json',dict(state=state,completed=n,total=len(jobs),time_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())))
 progress('CONTROL')
 control=run('8-0',0,int(refs['8-0']['second']),0,69)
 progress('RUNNING')
 print('CONTROL PASS',len(control),'Resume',n,'of',len(jobs),flush=True)
 with concurrent.futures.ThreadPoolExecutor(4) as pool:
  it=iter(pending);active=set()
  while True:
   while len(active)<4:
    job=next(it,None)
    if job is None:break
    active.add(pool.submit(work,job))
   if not active:break
   done,active=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
   for future in done:future.result();n+=1
   progress('RUNNING')
 result=finish(control)
 write(D/'result70.json',result)
 progress('COMPLETE')
 print('COMPLETE',sha(D/'result70.json'),flush=True)
if __name__=='__main__':
 try:main()
 except Exception:
  if '--verify' not in sys.argv:write(D/'error.json',dict(error=traceback.format_exc()[-1200:]))
  raise
