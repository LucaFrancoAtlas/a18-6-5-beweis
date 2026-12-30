from collections import Counter,defaultdict
A=defaultdict(list)
for l in open('../a19/aut.txt'):
    t,*p=map(int,l.split());A[t].append(p)
with open('data.in','w') as f:
 for t,l in enumerate(open('../a19/reps.txt')):
    print(len(A[t]),*map(int,l.split()),file=f)
    for p in A[t]:print(*p,file=f)
