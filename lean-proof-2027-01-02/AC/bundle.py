from pathlib import Path
import sys
size=int(sys.argv[1]) if len(sys.argv)>1 else 38500
for st in (0,1,2):
    names=[]
    data=''
    def release():
        if not data:return
        name=f'Unit{st}x{len(names):03}'
        Path(name+'.lean').write_text(f'import Root{st}\nimport Lookup\n'+data)
        names.append(name)
    for f in sorted(Path('.').glob('Branch'+str(st)+'x*.lean')):
        d=f.read_text().split('\n',2)[-1]
        if len(data)+len(d)>size:
            release()
            data=''
        data+=d
    release()
    f=Path(f'Full{st}.lean')
    d=f.read_text()
    f.write_text(''.join(f'import {name}\n' for name in names)+d[d.index('namespace AC.'):])
    print(st,len(names),flush=True)
