"""Write the Lean modules of one class. All output is data that Lean checks."""
import sys, os, struct, itertools
from pathlib import Path
import bisect
sys.setrecursionlimit(100000)
pc=int.bit_count
COM=[7<<(3*i) for i in range(5)]
HEAD="set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
def special(k,x,m,G,root):
    """A record settled by its individual certificate from the base package."""
    sys.path.insert(0,str(root/'Extra'));cwd=os.getcwd();os.chdir(root)
    try:
        from Leaf import cells
        _,F,G,base,pool,groups,unit=next(c for c in cells(k) if sorted(c[2])==sorted(G))
    finally:os.chdir(cwd)
    w=f'⟨{unit}, {groups}⟩' if unit else str(groups)
    return f"""noncomputable def {x} : List Nat := [{hex(m)}]
def {x}G : A18.Code := {G}
def {x}p0 : A18.Code := {base}
def {x}p1 : A18.Code := {pool}
theorem {x}e0 : A18.base F = {x}p0 := by decide +kernel
theorem {x}e1 : A18.candidates F {x}G = {x}p1 := by
  unfold A18.candidates
  rw [{x}e0]
  decide +kernel
def {x}w : {'GroupBound.Cert' if unit else 'List A18.Code'} := {w}
theorem {x}ok : {'A18.closedFast' if unit else 'A18.plain'} {x}p1 {x}w = true := by decide +kernel
theorem d{x} : ∀ m ∈ {x}, Closed F T m :=
  all_cons (special_sound (B := {x}G) (by decide +kernel) ({'A18.weighted_cell' if unit else 'A18.plain_cell'} {x}e1 {x}ok)) all_nil
"""
def emit(k,out,LA=2000,LB=2000,classes='classes.txt',tree='tree',bc='bcert'):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    F=[int(x) for x in open(classes).read().splitlines()[k].split()]
    fix=COM+F
    V=[w for w in range(65536) if pc(w)==4 and all(pc(w&c)<=1 for c in COM) and all(pc(w&f)<=2 for f in F)]
    S=[w for w in range(65536) if pc(w)==5 and all(pc(w&f)<=2 for f in fix)]
    P=[w for w in range(65536) if pc(w)==2 and all((w&c)!=w for c in COM)]
    TR=[w for w in range(65536) if pc(w)==3 and all(pc(w&c)<=1 for c in COM)]
    assert len(P)==105 and len(TR)==360 and len(V)<=300
    pi={p:i for i,p in enumerate(P)}
    bs=lambda w:[i for i in range(16) if w>>i&1]
    rows=[]
    for i,g in enumerate(V):
        b=bs(g);ps=sorted(pi[1<<x|1<<y] for x,y in itertools.combinations(b,2));ts=[t for t,w in enumerate(TR) if w&g==w]
        c=sum(1<<(300+p) for p in ps);d=1<<i|c|sum(1<<(405+t) for t in ts);rows.append((i,g,ps,b,ts,c,d))
    data=open(f'{bc}/{k:02}.bin','rb').read();D,D3,R=struct.unpack_from('<3I',data);o=12
    dic=list(struct.unpack_from(f'<{D}H',data,o));o+=2*D
    sol=[]
    for _ in range(R):
        h,n=data[o],data[o+1];z=struct.unpack_from(f'<{n}H',data,o+2);o+=2+2*n
        sol.append((h,[(x&16383,x>>14) for x in z]))
    assert o==len(data)
    dT=[(w,i) for i,w in enumerate(dic)]
    srows=[]
    for s in S:
        cs=[i for i,w in enumerate(dic) if (w&s==w if i<D3 else pc(w&s)>=4)]
        srows.append((s,[t for t,w in enumerate(TR) if w&s==w],cs))
    M=f'C{k:02}'
    L=['import Glue\nnamespace Packed.'+M+'\nopen Packed\n'+HEAD+f'def F : List Nat := {F}\nnoncomputable def GT : List GRow := [']
    L.append(',\n'.join(f'⟨{i},{g},{ps},{b},{ts},{hex(c)},{hex(d)}⟩' for i,g,ps,b,ts,c,d in rows)+']\n')
    look=[[(r[5],r[6]) for r in rows if p in r[2]] for p in range(105)]+[[]]*23
    for p in range(105):L.append(f'noncomputable def e{p} : List (Nat × Nat) := ['+','.join(f'({hex(c)},{hex(d)})' for c,d in look[p])+']\n')
    def tr(ix):
        if len(ix)==1:return f'(.leaf {"e%d"%ix[0] if ix[0]<105 else "[]"})'
        return f'(.node {tr(ix[0::2])} {tr(ix[1::2])})'
    L.append('noncomputable def look : Look := '+tr(list(range(128)))+'\n')
    NP=4;q=(len(srows)+NP-1)//NP;parts=[srows[i:i+q] for i in range(0,len(srows),q)]
    for j,pt in enumerate(parts):L.append(f'noncomputable def S{j} : List SRow := [\n'+',\n'.join(f'⟨{s},{ts},{cs}⟩' for s,ts,cs in pt)+']\n')
    PN=sum((bs(p)[0]|bs(p)[1]<<4)<<(8*i) for i,p in enumerate(P));TN=sum(w<<(16*i) for i,w in enumerate(TR));DN=sum(w<<(16*i) for i,w in enumerate(dic))
    L.append(f'def PN : Nat := {hex(PN)}\ndef TN : Nat := {hex(TN)}\ndef DN : Nat := {hex(DN)}\n')
    L.append('noncomputable def T : Tables := ⟨GT,look,['+','.join(f'S{j}' for j in range(len(parts)))+f'],PN,TN,DN,{D3},{D}⟩\n')
    L.append('theorem g1 : allR (growOK T) T.GT = true := by decide +kernel\n')
    for j in range(len(parts)):L.append(f'theorem s{j} : allR (quickRow T) S{j} = true := by decide +kernel\n')
    L.append('theorem good : Good F T := good_of g1 (by decide +kernel) (by decide +kernel) (by decide +kernel)\n  ('+''.join(f'all_cons s{j} (' for j in range(len(parts)))+'all_nil'+')'*len(parts)+') (by decide +kernel) (by decide +kernel) (by decide +kernel)\n')
    L.append('theorem member : F ∈ A18.classes := by decide +kernel\nend Packed.'+M+'\n')
    (out/f'{M}T.lean').write_text(''.join(L))
    # tree
    t=open(f'{tree}/{k:02}.bin','rb').read();n,=struct.unpack_from('<I',t);code=t[4:4+n];o=4+n;ca=[]
    for c in code:
        if c==0:
            h,m=t[o],t[o+1];v=h<<484
            for j in range(m):
                a,w=t[o+2+2*j],t[o+3+2*j];v+=w<<(4*a if a<105 else 420+4*(a-105))
            o+=2+2*m;ca.append(v)
    assert o==len(t)
    # sizes of subtrees: replay with states
    opts=look
    def kids(m,p):
        r=[m|d for c,d in opts[p] if not m&c];r.append(m|1<<(300+p));return r
    # token structure -> end position & leaf counts by scanning backwards
    N=len(code);arity=[0]*N;st=[0];states=[None]*N
    for i,c in enumerate(code):
        m=st.pop();states[i]=m
        if c>1:
            ch=kids(m,c-2);arity[i]=len(ch);st.extend(reversed(ch))
    assert not st
    end=[0]*N;na=[0]*(N+1);nb=[0]*(N+1)
    for i,c in enumerate(code):na[i+1]=na[i]+(c==0);nb[i+1]=nb[i]+(c==1)
    stack=[]
    for i in range(N-1,-1,-1):
        if arity[i]==0:stack.append(i+1)
        else:
            for _ in range(arity[i]):e=stack.pop()
            stack.append(e)
        end[i]=stack[-1]
    subs=[];root=bytearray();i=0
    def cost(i):return (na[end[i]]-na[i])+4*(nb[end[i]]-nb[i])
    while i<N:
        if cost(i)<=LA or arity[i]==0:subs.append(i);root.append(0);i=end[i]
        else:root.append(code[i]);i+=1
    units=[];cur=[];cc=0
    for i in subs:
        if cur and cc+cost(i)>LA*1.15:units.append(cur);cur=[];cc=0
        cur.append(i);cc+=cost(i)
    if cur:units.append(cur)
    units=[u[::-1] for u in units]   # start records are listed last subtree first
    num=lambda b:hex(int.from_bytes(bytes(b),'little'))
    def packed(vals,w):  # lanes, lowest first, in pieces
        q=32;pcs=[hex(sum(v<<(w*j) for j,v in enumerate(vals[i:i+q]))) for i in range(0,len(vals),q)]
        return f'Lanes.encL (Nat.pow 2 {w*q}) ['+',\n'.join(pcs)+']'
    # group B records of consecutive units into chunks
    files=[];chunks=[];cur=[];cn=0;ub={}
    for u,us in enumerate(units):
        bl=[(states[j],nb[j]) for i in us for j in range(i,end[i]) if code[j]==1][::-1];ub[u]=bl
        if bl:
            cur.append(u);cn+=len(bl)
            if cn>=LB:chunks.append(cur);cur=[];cn=0
    if cur:chunks.append(cur)
    where={}
    for c,us in enumerate(chunks):
        L=[f'import {M}T\nnamespace Packed.{M}.K{c}\nopen Packed\n'+HEAD];vals=[];rec=[]
        for u in us:
            where[u]=c;rec+=[m for m,n in ub[u] if sol[n][0]];vals+=[sol[n] for _,n in ub[u] if sol[n][0]]
        n=len(rec);zz=[0]*((D+7)//8);hh=0;kk=[0]*23
        for r,(h,z) in enumerate(vals):
            hh|=h<<(16*r)
            for a,w in z:zz[a//8]|=w<<(16*r+2*(a%8))
        for r,m in enumerate(rec):
            x=m>>405
            for q in range(23):kk[q]|=((x>>(16*q))&65535)<<(16*r)
        L.append(f'noncomputable def Z : Nat := Lanes.encL (Nat.pow 2 {16*n}) ['+',\n'.join(map(hex,zz))+']\n')
        L.append(f'noncomputable def K : Nat := Lanes.encL (Nat.pow 2 {16*n}) ['+',\n'.join(map(hex,kk))+f']\ndef h : Nat := {hex(hh)}\n')
        for j in range(len(parts)):L.append(f'theorem p{j} : checkB {n} K Z h S{j} = true := by decide +kernel\n')
        L.append(f'theorem pa : ∀ P ∈ T.ST, checkB {n} K Z h P = true := '+''.join(f'all_cons p{j} (' for j in range(len(parts)))+'all_nil'+')'*len(parts)+f'\ntheorem pc : checkC {n} Z h T.D = true := by decide +kernel\n')
        off=0;blocks=[];names={}   # blocks of at most 400 records; small units share one
        for u in us:
            sub=[];run=[]
            def flush():
                for q in range(0,len(run),400):sub.append((f'b{u}_{len(sub)}',run[q:q+400],True))
                run.clear()
            for m,n_ in ub[u]:
                if sol[n_][0]:run.append(m)
                else:flush();sub.append((f'b{u}_{len(sub)}',[m],False));L[0]=L[0].replace('\nnamespace','\nimport Special\nnamespace',1) if 'import Special' not in L[0] else L[0]
            flush();names[u]=[x[0] for x in sub]
            for x,v,ok in sub:
                if not ok:L.append(special(k,x,v[0],[g for i,g,*_ in rows if v[0]>>i&1],Path(classes).parent));continue
                if len(sub)==1 and blocks and blocks[-1][0] and sum(len(y[1]) for y in blocks[-1][1])+len(v)<=400:blocks[-1][1].append((x,v))
                else:blocks.append((len(sub)==1,[(x,v)]))
        for c2,(_,bs_) in enumerate(blocks):
            for x,v in bs_:L.append(f'noncomputable def {x} : List Nat := ['+',\n'.join(map(hex,v))+']\n')
            nm=[x for x,_ in bs_];L.append(f'noncomputable def q{c2} : List Nat := '+' ++ ('.join(nm)+')'*(len(nm)-1)+f'\ntheorem k{c2} : checkK {n} {off} K q{c2} (List.range 360) = true := by decide +kernel\n')
            L.append(f'theorem r{c2} : ∀ m ∈ q{c2}, Closed F T m := rows_sound good (by decide +kernel) k{c2} pc pa\n')
            for y,x in enumerate(nm):
                pr=f'r{c2}'
                for _ in range(y):pr=f'(all_right {pr})'
                if y<len(nm)-1:pr=f'all_left {pr}'
                L.append(f'theorem d{x} : ∀ m ∈ {x}, Closed F T m := {pr}\n')
            off+=sum(len(v) for _,v in bs_)
        for u in us:
            nm=names[u];pr='d'+nm[-1]
            for x in nm[-2::-1]:pr=f'all_join d{x} ({pr})'
            L.append(f'noncomputable def b{u} : List Nat := '+' ++ ('.join(nm)+')'*(len(nm)-1)+f'\ntheorem d{u} : ∀ m ∈ b{u}, Closed F T m := {pr}\n')
        assert off==n
        L.append(f'end Packed.{M}.K{c}\n');(out/f'{M}K{c}.lean').write_text(''.join(L));files.append(f'{M}K{c}')
    G=2;un=[]
    for a in range(0,len(units),G):
        us=range(a,min(a+G,len(units)));imp=sorted({where[u] for u in us if u in where})
        L=[f'import {M}T\n'+''.join(f'import {M}K{c}\n' for c in imp)+f'namespace Packed.{M}\nopen Packed\n'+HEAD]
        for u in us:
            js=[j for i in units[u] for j in range(i,end[i])];z=[ca[na[j]] for j in js if code[j]==0][::-1]
            bn=f'K{where[u]}.b{u}' if u in where else '[]';bp=f'K{where[u]}.d{u}' if u in where else 'all_nil'
            L.append(f'noncomputable def m{u} : List Nat := ['+',\n'.join(hex(states[i]) for i in units[u])+']\n')
            L.append(f'noncomputable def z{u} : Nat := {packed(z,768)}\ntheorem u{u} : ∀ m ∈ m{u}, Closed F T m := unit_sound (Bs := {bn}) good {bp}\n  (show walk T (unitK T z{u} {bn}) {len(js)} {num([code[j] for j in js])} m{u} [] [] = true by decide +kernel)\n')
        L.append(f'end Packed.{M}\n');(out/f'{M}U{a//G}.lean').write_text(''.join(L));un.append(f'{M}U{a//G}')
    L=[''.join(f'import {u}\n' for u in un)+f'namespace Packed.{M}\nopen Packed\n'+HEAD]
    R_=list(reversed(range(len(units))))
    L.append('noncomputable def Ms : List Nat := '+' ++ ('.join(f'm{u}' for u in R_)+')'*(len(R_)-1)+'\n')
    pr=f'u{R_[-1]}'
    for u in R_[-2::-1]:pr=f'all_join u{u} ({pr})'
    L.append(f'theorem allM : ∀ m ∈ Ms, Closed F T m := {pr}\n')
    L.append(f'theorem closed : Closed F T 0 := root_sound good allM\n  (show walk T (rootK Ms) {len(root)} {num(root)} [0] [] [] = true by decide +kernel)\n#print axioms closed\nend Packed.{M}\n')
    (out/f'{M}.lean').write_text(''.join(L))
    return dict(k=k,V=len(V),S=len(S),D=D,A=len(ca),B=R,units=len(units),chunks=len(chunks),parts=len(parts),mods=[f'{M}T']+files+un+[M])
if __name__=='__main__':
    r=emit(int(sys.argv[1]),sys.argv[2]);print({a:b for a,b in r.items() if a!='mods'})
    Path(sys.argv[2],'mods.txt').write_text('\n'.join(r['mods']))
