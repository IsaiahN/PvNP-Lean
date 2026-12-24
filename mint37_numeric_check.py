#!/usr/bin/env python3
import math, itertools, random

def bad_fraction(w, t, I):
    n=len(w); I=set(I); J=[j for j in range(n) if j not in I]
    P=sum(w[j] for j in I if w[j]>0); N=sum(w[j] for j in I if w[j]<0); W=sum(abs(w[j]) for j in I)
    lo=t-P; hi=t-N-1
    total=2**len(J); bad=0
    for bits in range(total):
        s=0
        for idx,j in enumerate(J):
            if bits>>idx &1: s+=w[j]
        if lo<=s<=hi: bad+=1
    return bad/total, W, J

def local_bound(w, J, W):
    a=[abs(w[j]) for j in J if w[j]!=0]
    m=len(a)
    sig=math.sqrt(sum(x*x for x in a)) if a else 0.0
    if sig==0: return 1.0, sig, m, 0.0
    rho=sum(x**3 for x in ((w[j] if False else 0) for j in [])) # placeholder
    rho=sum(abs(w[j])**3 for j in J)/ (sig**3)
    val=(1+W/sig)/math.sqrt(m+1)+rho
    return min(1.0,val), sig, m, rho

def test_family(w,t,name):
    n=len(w); worst=0; worstI=None; worstavg=0
    for k in range(1,n+1):
        tot=0.0; totn=0; bnd=0.0
        for I in itertools.combinations(range(n),k):
            f,W,J=bad_fraction(w,t,list(I))
            b,_,_,_=local_bound(w,J,W)
            tot+=f; bnd+=b; totn+=1
            ratio=(f/b) if b>0 else (0 if f==0 else float('inf'))
            if ratio>worst: worst=ratio; worstI=(k,I,f,b)
        avg=tot/totn; avgb=bnd/totn
        worstavg=max(worstavg, avg/avgb if avgb>0 else 0)
    print(f"{name}: worst per-I f/bound={worst:.4f} at {worstI}, worstavg ratio={worstavg:.4f}")
    return worst, worstavg

random.seed(0)
# families, median-ish thresholds
fams=[]
fams.append(([1]*8,4,"equal8"))
fams.append(([1]*10,5,"equal10"))
fams.append(([2**i for i in range(8)],127,"superinc8"))
fams.append(([1000]+[1]*7,1002,"huge8"))
fams.append(([10**6]+[1]*7,10**6,"huge1e6"))
fams.append((list(range(1,9)),18,"1..8"))
for r in range(5):
    w=[random.randint(-10,10) for _ in range(8)]
    if all(x==0 for x in w): w[0]=1
    s=sum(w); fams.append((w, s//2, f"rand{r}"))
# edge: zero outside possible via I covering support
fams.append(([1,0,0,0,0,0,0,0],0,"single1"))
fams.append(([5],2,"n1dict"))
maxw=0; maxa=0
for w,t,nm in fams:
    ww,aa=test_family(w,t,nm)
    maxw=max(maxw,ww); maxa=max(maxa,aa)
print(f"OVERALL max per-I ratio={maxw:.4f} maxavg={maxa:.4f}")

# char fun factorization: E exp(i t S) = prod cos(t a_i), S=sum eps_i a_i
print("\ncharfun check:")
for w in ([1]*5,[1,2,3,4,5],[10,1,1,1,1]):
    for t in (0.3,1.0,2.5):
        N=2**len(w); re=0; im=0
        for bits in range(N):
            s=sum((1 if (bits>>i&1) else -1)*w[i] for i in range(len(w)))
            re+=math.cos(t*s); im+=math.sin(t*s)
        re/=N; im/=N
        prod=1.0
        for a in w: prod*=math.cos(t*a)
        print(f" w={w} t={t}: E={re:.6f}+{im:.6f}i prod={prod:.6f} diff={abs(re-prod)+abs(im):.2e}")
# local limit atom: max P(S=s) vs 1/sigma + rho
print("\natom check (max atom / (1/sigma+rho)):")
for w in ([1]*8,[1]*10,[2**i for i in range(7)],[10,1,1,1,1,1,1]):
    sig=math.sqrt(sum(x*x for x in w)); rho=sum(abs(x)**3 for x in w)/sig**3
    cnt={}
    for bits in range(2**len(w)):
        s=sum((1 if (bits>>i&1) else -1)*w[i] for i in range(len(w)))
        cnt[s]=cnt.get(s,0)+1
    mx=max(cnt.values())/(2**len(w))
    bound=1/sig+rho
    print(f" w={w}: maxatom={mx:.4f} 1/sig+rho={bound:.4f} ratio={mx/bound:.4f} 1/sig={1/sig:.4f} rho={rho:.4f}")
print("DONE")
