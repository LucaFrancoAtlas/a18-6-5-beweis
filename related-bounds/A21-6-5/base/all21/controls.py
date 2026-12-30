"""One complete positive case, one relabelling, five targeted rejection tests."""
from pathlib import Path
import subprocess
import sys
exe, pool, source = sys.argv[1:]
original=Path(source).read_text().splitlines()[0].split()
assert len(original)==64 and original[0]=='edge'
def run(row, expected):
    result=subprocess.run([exe,pool,'--all'],input=' '.join(row)+'\n',text=True,capture_output=True,timeout=10)
    if result.returncode!=expected: raise AssertionError((expected,result.returncode,result.stdout,result.stderr))
    if expected==0:
        data=result.stdout.split()
        assert len(data)==12 and data[8]=='18' and data[11]=='excluded' and int(data[9])<590
        return data[6:10]
    print('Rejected',result.stderr.strip())
p=run(original,0)
print('Positive',p)
a=original.copy()
a[4:34],a[34:]=original[34:],original[4:34]
assert run(a,0)==p
run(original[:-1],2)
a=original.copy();a[6]=a[5];run(a,2)
a=original.copy();a[7]=str(int(a[7])|1<<21);run(a,2)
a=original.copy();a[34:]=original[4:34];run(a,2)
# Keep the size and pivot of a changed block, but force a collision with another block.
u,v=map(int,original[5:7]);diff=u&~v;added=v&~u
a=original.copy();a[5]=str((u^(diff&-diff))|(added&-added))
assert int(a[5]).bit_count()==5
run(a,2)
print('OK')
