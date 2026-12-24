import math, itertools
def bf(w,t,I):
    n=len(w); I=set(I); J=[j for j in range(n) if j not in I]
    P=sum(w[j] for j in I if w[j]>0); N=sum(w[j] for j in I if w[j]<0); W=sum(abs(w[j]) for j in I)
    lo=t-P; hi=t-N-1; bad=0
    for bits in range(2**len(J)):
        s=sum(w[j] for idx,j in enumerate(J) if bits>>idx & 1)
        if lo<=s<=hi: bad+=1
    return bad/2**len(J), W, J
def lb(w,J,W):
    a=[w[j] for j in J if w[j]!=0]; m=len(a)
    sig=math.sqrt(sum(x*x for x in a)) if a else 0
    if sig==0: return 1.0
    rho=sum(abs(w[j])**3 for j in J)/sig**3
    return min(1.0,(1+W/sig)/math.sqrt(m+1)+rho)
for w,t,nm in [([1]*10,5,'eq10'),([2,4,8,16,32,64,128,256],200,'sup'),([1000]+[1]*7,1004,'huge'),(list(range(1,9)),18,'1..8')]:
    worst=0; wi=None
    for k in range(1,len(w)+1):
        for I in itertools.combinations(range(len(w)),k):
            f,W,J=bf(w,t,list(I)); b=lb(w,J,W)
            if b<1 and b>0:
                r=f/b
                if r>worst: worst=r; wi=(k,I,f,b)
    print(nm,'nontrivial worst',worst,wi)
