"""Exact scalar growth brackets and nonzero modular minors on a genuine cubic tube."""
from fractions import Fraction
from itertools import product
import numpy as np


def kernels(n,prime=None):
    rows=list(product((-1,1),repeat=n))
    def value(edges,energy):
        k=(edges+energy)//2
        return (25**k*16**(edges-k) if prime is None else
                pow(25,k,prime)*pow(16,edges-k,prime)%prime)
    M=[[value(2*n,sum((a[i]+a[(i+1)%n])*b[i] for i in range(n))) for b in rows] for a in rows]
    D=[[value(n,sum(x*y for x,y in zip(a,b))) for b in rows] for a in rows]
    dtype=object if prime is None else np.int64
    return np.array(M,dtype=dtype),np.array(D,dtype=dtype)


def bracket(n,steps):
    m,d=kernels(n)
    g=np.ones_like(d)
    scale=20**(5*n)
    last=None
    for p in range(max(steps)+1):
        nxt=m@(d*g)@m.T
        lo=Fraction(np.sum(d*nxt),scale*np.sum(d*g))
        hi=Fraction(nxt[0,0],scale*g[0,0])  # all minus equals all plus.
        assert lo<=hi and (last is None or last[0]<=lo<=hi<=last[1])
        if p in steps:
            print(p,lo.numerator*10**6//lo.denominator,
                  -(-hi.numerator*10**6//hi.denominator),"millionths")
        g,last=nxt,(lo,hi)


def spectrum(n,dsize,prime=1000003):
    M,D=kernels(n,prime)
    g=np.ones_like(D)
    moments=[]
    # Positive factors from scale 20 do not affect real Hankel rank.
    for p in range(4*dsize):
        if p>=2 and p%2==0: moments.append(int(np.sum(D*g)%prime))
        g=((M@((D*g)%prime))%prime)@M.T%prime
    mat=np.array([moments[i:i+dsize] for i in range(dsize)],dtype=np.int64)
    rank=0
    for col in range(dsize):
        indices=np.flatnonzero(mat[rank:,col])
        if not len(indices): continue
        row=rank+int(indices[0])
        mat[[rank,row]]=mat[[row,rank]]
        pivot=pow(int(mat[rank,col]),-1,prime)
        factors=mat[rank+1:,col]*pivot%prime
        mat[rank+1:]=(mat[rank+1:]-factors[:,None]*mat[rank])%prime
        rank+=1
    print("period",n,"moment matrix size",dsize,"certified rank >=",rank)


if __name__=="__main__":
    bracket(4,(0,1,2,4,8,16))
    for n in (2,3,4,5,6): spectrum(n,96)
