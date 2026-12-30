"""Measure the 20-2 case before and after the earlier-orbit restriction."""
import subprocess, tempfile
from pathlib import Path
src=Path("main.cpp").read_text()
src=src.replace('void project(', 'long long hist[17][17]={};\nvoid project(')
src=src.replace('if(excluded>>p&1)continue;', '')
src=src.replace('if(pc(centers)>=6)join(0,centers,B{},B{});', '++hist[pc(centers)][pc(centers & ~excluded)];')
src=src.replace('        cout<<t<<" "', '''        for(int i=0;i<17;i++)for(int j=0;j<17;j++)if(hist[i][j])
            cerr<<"hist "<<i<<" "<<j<<" "<<hist[i][j]<<endl;
        cout<<t<<" "''')
with tempfile.TemporaryDirectory() as d:
    code=Path(d)/'lens.cpp'
    code.write_text(src)
    exe=Path(d)/'lens'
    subprocess.run(['g++','-std=c++17','-O3','-march=native',str(code),'-o',str(exe)],check=True)
    r=subprocess.run([str(exe),'roots','20','2'],capture_output=True,check=True,text=True)
    hist=[tuple(map(int,l.split()[1:])) for l in r.stderr.splitlines() if l.startswith('hist ')]
    print(r.stdout.strip())
    print('before after frequency')
    for row in hist:print(*row)
    print('at least six before',sum(n for a,b,n in hist if a>=6))
    print('at least six after',sum(n for a,b,n in hist if b>=6))
    print('max after',max(b for a,b,n in hist))
    if sum(n for a,b,n in hist)!=4564 or any(b>=6 for a,b,n in hist):
        raise SystemExit('unexpected histogram')
