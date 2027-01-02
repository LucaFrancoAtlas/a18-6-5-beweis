"""Generate a partner proof tree from the original 15-block families."""
from pathlib import Path
import itertools, struct, subprocess

def prepare(idx,project,dest,exe):
    F=list(map(int,(project/'classes.txt').read_text().splitlines()[idx].split()))
    G=list(struct.iter_unpack('<15H',(project/f'links/{idx:02}.links').read_bytes()))
    W=[]
    for c in itertools.combinations(range(16),4):
        w=sum(1<<j for j in c)
        if all((w&(7<<3*i)).bit_count()<=1 for i in range(5)) and all((w&u).bit_count()<=2 for u in F):
            W.append(w)
    data=' '.join(map(str,[len(W),len(G)]+W))+'\n'+'\n'.join(' '.join(map(str,row)) for row in G)+'\n'
    with (dest/'tree.bin').open('wb') as stream:
        subprocess.run([str(exe.resolve())],input=data.encode(),stdout=stream,check=True)
    return F,G,W

def make_tree(idx,project,dest,exe):
    F,G,W=prepare(idx,project,dest,exe)
    return emit(idx,dest,F,G,W)

def emit(idx,dest,F,G,W):
    raw=(dest/'tree.bin').read_bytes()
    prefix=f'PC{idx:02}'
    root=prefix+'Root'
    name=prefix+'Cover'
    first='A18.Pilot02' if idx==2 else prefix
    ns='A18.Pilot02' if idx==2 else prefix
    trueW=sorted(W)
    U=(1<<len(W))-1
    C=sum((1<<(320*p+j)) for p in range(16) for j,w in enumerate(trueW) if w>>p&1)
    (dest/(root+'.lean')).write_text(f'''import PCBridge
import {first}
namespace {name}
open A18 PC {ns}
def C : Nat := {hex(C)}
def U : Nat := {U}
def fallback : Code := {list(G[0])}
def pick : Nat → Code := PC.lookup rows fallback
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem member : fallback ∈ rows := by decide +kernel
theorem exact_table : good C U (allowed F) = true := by decide +kernel
#print axioms exact_table
end {name}
''')
    if idx!=2:
        f=dest/(root+'.lean')
        s=f.read_text()
        s=s[:s.index('def fallback')] + 'def pick : Nat → Code := '+ns+'.pick\n'+s[s.index('set_option'):]
        s=s.replace('theorem member : fallback ∈ rows := by decide +kernel\n','')
        f.write_text(s)
    data=[]
    for w in W:
        j=trueW.index(w)
        m=sum(1<<i for i,v in enumerate(trueW) if (w&v).bit_count()<=1)
        quad=[a for a in range(16) if w>>a&1]
        data.append((1<<j,m,quad,sum(x<<4*i for i,x in enumerate(quad)).to_bytes(2,'little')))
    pos=0
    # Result tuple is (size, fuel, packed data or None, state, split or None).
    def read(v,k,a):
        nonlocal pos
        j=struct.unpack_from('<H',raw,pos)[0];pos+=2
        if not k:
            assert j<len(G) and tuple(sorted(a))==G[j]
            return 1,1,raw[pos-2:pos],(v,k,a),None
        if j==0:
            pos+=k-1
            return 1,1,b'\0'+raw[pos-k+1:pos],(v,k,a),None
        t,m,q,header=data[j-1]
        assert v&t
        L=read(v&m,k-1,[W[j-1]]+a)
        R=read(v-t,k,a)
        n=L[0]+R[0]+1
        f=max(L[1],R[1])+1
        if n<480:
            b=header+(len(L[2])*8).to_bytes(3,'little')+L[2]+R[2]
            return n,f,b,(v,k,a),None
        return n,f,None,(v,k,a),(q,L,R)
    tree=read(U,15,[])
    assert pos==len(raw)
    def statement(t):
        v,k,a=t[3]
        return f'PC.Covered C pick {k} {v} {a}'
    def emit_rec(t,buf,tag):
        if t[2] is not None:
            rhs=f'.eval {t[1]} {hex(int.from_bytes(t[2],"little"))} (by decide +kernel)'
        else:
            q,L,R=t[4]
            x=emit_rec(L,buf,tag);y=emit_rec(R,buf,tag)
            rhs='.branch '+' '.join(map(str,q))+f' (by decide) {x} {y}'
        p=tag+str(len(buf))
        buf.append(f'theorem {p} : {statement(t)} := {rhs}')
        return p
    units=[];links=[];buf=[];n=0
    def flush():
        nonlocal buf,n
        if not buf:return
        mod=prefix+f'Unit{len(units):04}'
        units.append(mod)
        (dest/(mod+'.lean')).write_text(f'import {root}\nnamespace {name}.{mod}\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\n'+'\n'.join(buf)+f'\n#print axioms p{len(buf)-1}\nend {name}.{mod}\n')
        buf=[];n=0
    def step(t):
        nonlocal n
        if t[0]<2300:
            if n+t[0]>5100: flush()
            p=emit_rec(t,buf,'p')
            n+=t[0]
            return prefix+f'Unit{len(units):04}.'+p
        q,L,R=t[4]
        x=step(L);y=step(R)
        p='join'+str(len(links))
        links.append(f'theorem {p} : {statement(t)} := .branch '+' '.join(map(str,q))+f' (by decide) {x} {y}')
        return p
    p=step(tree);flush()
    finish=prefix+'Full'
    proof='all_nine' if idx==2 else 'verified'
    (dest/(finish+'.lean')).write_text(''.join(f'import {u}\n' for u in units)+f'namespace {name}\nopen A18 PC {ns}\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\n'+'\n'.join(links)+f'''
theorem checked : PC.Covered C pick 15 U [] := {p}
theorem listed : Listed F rows := PC.listed_of_root exact_table checked member
theorem closed (G : Code) (hG : Partners F G) : ∃ B, G.Perm B ∧ Certified F B := by
  obtain ⟨B,hb,hp⟩ := listed G hG
  exact ⟨B,hp,{proof} B hb⟩
#check closed
#print axioms checked
#print axioms listed
#print axioms closed
end {name}
''')
    if idx!=2:
        f=dest/(finish+'.lean')
        s=f.read_text()
        s=s[:s.index('theorem listed')]+f"""theorem closed (G : Code) (hG : Partners F G) : ∃ B, G.Perm B ∧ Certified F B := by
  obtain ⟨i,hi⟩ := PC.partner_covered exact_table checked hG
  exact ⟨pick i, hi, {ns}.pick_cert i⟩
#check closed
#print axioms checked
#print axioms closed
end {name}
"""
        f.write_text(s)
    print(f'class {idx} words {len(W)} all {len(G)} rows, {tree[0]} nodes, {len(units)} modules',flush=True)
    return root, units, finish
