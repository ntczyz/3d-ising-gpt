"""Finite cross-section Collatz certificate using only integer arithmetic at verification."""
from fractions import Fraction as Q
from math import ceil, factorial, log
import numpy as np

def lattice(n,skew):
    if skew:
        sites=[(u,v) for u in range(2*n) for v in range(2*n) if (u-v)%2==0]
        edges=[(sites.index((u,v)),sites.index(((u+1)%(2*n),(v+d)%(2*n))))
               for u,v in sites for d in (1,-1)]
    else:
        sites=[(u,v) for u in range(n) for v in range(2*n)]
        edges=[(sites.index((u,v)),sites.index(((u+du)%n,(v+dv)%(2*n))))
               for u,v in sites for du,dv in ((1,0),(0,1))]
    return len(sites),edges

def vertical(v,a,b,n):
    for bit in range(n):
        h=1<<bit
        w=v.reshape((-1,2*h))
        l,r=w[:,:h].copy(),w[:,h:].copy()
        w[:,:h],w[:,h:]=a*l+b*r,b*l+a*r
    return v

def certify(n,skew,q):
    N,edges=lattice(n,skew)
    xs=np.arange(1<<N,dtype=np.int32)
    m=np.zeros(len(xs),dtype=np.int32)
    for i,j in edges:
        m+=(((xs>>i)^(xs>>j))&1)==0
    w=float(q)**m
    v=np.ones_like(w)
    for _ in range(70):
        v=w*vertical(v,float(q),1,N)
        v/=v.max()
    v=np.maximum(1,np.rint(v*10**17).astype(np.int64)).astype(object)
    a,b=q.numerator,q.denominator
    wn=np.array([a**i*b**(2*N-i) for i in range(2*N+1)],dtype=object)
    T=wn[m]*vertical(v.copy(),a,b,N)
    den=(a*b)**(3*N//2)
    scale=10**9
    # Max integer upward rounding gives an exact positive-vector certificate.
    num=max((T*scale+den*v-1)//(den*v))
    assert np.all(T*scale<=num*den*v)
    return Q(num,scale)

if __name__=="__main__":
    K=Q("0.221654626")
    x=2*K
    s=sum(x**j/factorial(j) for j in range(21))
    hi=s+x**21/factorial(21)/(1-x/22)
    q=Q(ceil(hi*10**8),10**8)
    assert s<hi<=q
    print("upper rational exp(2K)",q)
    for n in (2,3):
        for skew in (False,True):
            bound=certify(n,skew,q)
            print(n,skew,bound,log(bound)/(2*n*n),flush=True)
