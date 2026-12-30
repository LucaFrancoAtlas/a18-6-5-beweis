for e in range(1,11):
    r=20-e
    values=[]
    for t in range(1+min(17,(5+4*e)//3)):
        if max(6*r-6*t,5*r-4*t)>(17-t)*(16-t)//2: continue
        c=2
        if e==1 and t>=1: c=0
        if e==2 and t>=2 or e==3 and t>=4: c=1
        n=t*max(0,4-4*e+2*t)
        values.append((3*t+3+c-n,t))
    bound,witness=max(values)
    if 3*bound>16*e: raise ValueError("bound")
    print(e,bound,witness)
