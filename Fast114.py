from numba import njit
import numpy as np
from FreeModes114 import moments

@njit
def run(h,w,nsteps,p):
    a=h*w
    v=np.ones(1<<a,np.int64)
    wt=v.copy()
    seq=np.empty(nsteps,np.int64)
    for x in range(len(v)):
        for i in range(h):
            for j in range(w):
                k=i*w+j
                for step,allowed in [(1,j+1<w),(w,i+1<h)]:
                    if allowed and (((x>>k)^(x>>(k+step)))&1):
                        wt[x]=(wt[x]+(wt[x]%2)*p)//2
    for s in range(nsteps):
        acc=0
        for x in range(len(v)):
            v[x]=v[x]*wt[x]%p
            acc+=v[x]
        seq[s]=acc%p
        for k in range(a):
            b=1<<k
            for start in range(0,len(v),2*b):
                for j in range(b):
                    x=start+j
                    y=x+b
                    l,r=v[x],v[y]
                    v1=l+(r+(r%2)*p)//2
                    v2=r+(l+(l%2)*p)//2
                    v[x]=v1-p if v1>=p else v1
                    v[y]=v2-p if v2>=p else v2
    return seq

@njit
def rank(s,p):
    n=len(s)
    c=np.zeros(n+1,np.int64); c[0]=1
    b=c.copy(); L=0; m=1; inv=1
    for i in range(n):
        d=s[i]
        for j in range(1,L+1): d+=s[i-j]*c[j]
        d%=p
        if d==0:
            m+=1
            continue
        prev=c.copy()
        for j in range(n+1-m): c[j+m]=(c[j+m]-d*inv%p*b[j])%p
        if 2*L<=i:
            L=i+1-L; b=prev; inv=1
            for digit in bin_exp(p-2):
                inv=inv*inv%p
                if digit: inv=inv*d%p
            m=1
        else: m+=1
    return L

@njit
def bin_exp(n):
    digits=[]
    while n:
        digits.append(n%2)
        n//=2
    return digits[::-1]

if __name__=='__main__':
    for h,w,cap in [(3,3,51),(3,4,576),(3,5,4320),(4,4,4324)]:
        p=65521
        s=run(h,w,2*cap+2,p)
        assert list(s[:8])==moments(h,w,8,p)
        print(h,w,p,len(s),rank(s,p),list(s[:4]),flush=True)
