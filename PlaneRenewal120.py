"""Integer certificates for the scalar renewal on a finite free section."""
from fractions import Fraction as Q
from math import gcd,lcm
from functools import reduce
import numpy as np

def system(h,w,t,v):
    a=h*w
    edges=[(i*w+j,i*w+j+1) for i in range(h) for j in range(w-1)]
    edges += [(i*w+j,(i+1)*w+j) for i in range(h-1) for j in range(w)]
    weights=[]
    for x in range(1<<a):
        e=sum(((x>>i)^(x>>j))&1 for i,j in edges)
        weights.append((t.denominator-t.numerator)**e*(t.denominator+t.numerator)**(len(edges)-e))
    for i in range(a):
        for j in range(1<<a):
            if not j&(1<<i):
                k=j^(1<<i)
                weights[j],weights[k]=weights[j]+weights[k],weights[j]-weights[k]
    gg=reduce(gcd,weights)
    g=[x//gg for x in weights]; Z=g[0]
    sets=[i for i in range(1,1<<a) if i.bit_count()%2==0]
    d=[v.numerator**i.bit_count()*v.denominator**(a-i.bit_count()) for i in sets]
    D=v.denominator**a
    A=np.array([[di*(Z*g[i^j]-g[i]*g[j]) for j in sets] for i,di in zip(sets,d)],dtype=object)
    Ad=D*Z**2
    aa=gcd(Ad,reduce(gcd,A.flat))
    A//=aa; Ad//=aa
    u=np.array([di*g[i] for i,di in zip(sets,d)],dtype=object)
    return sets,g,Z,A,Ad,u,D*Z

def enclose(h,w,t,v,n):
    sets,g,Z,A,Ad,u,ud=system(h,w,t,v)
    assert min(A.flat)>=0 and min(u)>0
    mu=[]
    gv=np.array([g[i] for i in sets],dtype=object)
    for k in range(n+1):
        mu.append(Q(int(gv@u),Z*ud))
        nxt=A@u
        if k==n:
            R=max(Q(int(b),int(a)*Ad) for a,b in zip(u,nxt))
            break
        u=nxt;ud*=Ad
    def compare(z,upper):
        if upper and z<=R:return True
        b=mu[-1]/(1-R/z) if upper else mu[-1]
        for x in reversed(mu[:-1]): b=x+b/z
        return 1+b>z
    scale=10**22
    def root(upper):
        lo=scale
        hi=scale*2
        while compare(Q(hi,scale),upper): hi*=2
        while hi-lo>1:
            mid=(hi+lo)//2
            if compare(Q(mid,scale),upper):lo=mid
            else:hi=mid
        return hi if upper else lo
    return root(False),root(True),scale,R,mu

if __name__=='__main__':
    for h,w in [(2,3),(3,3)]:
        for n in (2,6,12):
            lo,hi,s,r,_=enclose(h,w,Q(11,50),Q(11,50),n)
            print(h,w,n,lo,hi,s,'gap',float(Q(hi-lo,s)),flush=True)
