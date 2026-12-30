from collections import defaultdict
A=defaultdict(list)
for l in open('route.txt'):
    k,f,n=map(int,l.split());A[k].append((f,n))
B={int(l.split()[0]):int(l.split()[-1])for l in open('make.txt')}
assert A.keys()==B.keys()
Q=[]
for k,v in A.items():
    n=sum(b for a,b in v)
    if n*B[k]>5e9:Q.extend((b*B[k],k,a)for a,b in v)
    else:Q.append((n*B[k],k,0))
for _,k,a in sorted(Q,reverse=True):print(k,a)
