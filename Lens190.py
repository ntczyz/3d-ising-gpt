"""Shortest paths leaving a ball about a bond, for arbitrary dimension.
The direct check enumerates physical simple paths without using the lift.
"""
from collections import defaultdict
from functools import cache
from math import comb
from CheckOrbit190 import save

def density(n,top):
    b=[[1]+[0]*(top+1)]
    f=[[0]*(top+2)]
    for j in range(1,n+1):
        c=[sum(comb(r,i)**2*b[-1][r-i] for i in range(r+1)) for r in range(top+2)]
        a=[0]
        for r in range(1,top+2):
            a.append(c[r]-sum(a[k]*c[r-k] for k in range(1,r)))
            assert a[r]%j==0
        b.append(c)
        f.append(a)
    def signed(x):
        return sum((-1)**(n-1-j)*2**j*comb(n-1,j)*x(j) for j in range(n))
    out={}
    for r in range(1,top+1):
        plane=signed(lambda j:b[j][r])
        left=signed(lambda j:f[j+1][r+1]//(j+1))
        lower=2*left-plane
        arm=signed(lambda j:(1+j)**r)
        assert left>=plane>=0 and arm>=1
        if n==3:
            assert r*r*b[3][r]==(10*r*r-10*r+3)*b[3][r-1]-9*(r-1)**2*b[3][r-2]
            assert lower==8*f[3][r+1]//3-4*(r+3)*comb(2*r,r)//(r+1)+4
            assert arm==4*3**r-4*2**r+1
        out[r]=[plane,left,lower,arm,arm**2]
    return out

def explicit(n,r):
    x=(0,)*n
    y=(1,)+(0,)*(n-1)
    @cache
    def info(a):
        s=sum(map(abs,a[1:]))
        return s+min(abs(a[0]),abs(a[0]-1)),s+abs(a[0]-1)
    @cache
    def nbr(a):
        return [a[:j]+(a[j]+i,)+a[j+1:] for j in range(n) for i in (-1,1)]
    paths=defaultdict(int)
    seen=set([x])
    L=2*r+1
    def go(a,k,mask):
        if a==y:
            if mask:
                assert k==L
                paths[mask]+=1
            return
        h,d=info(a)
        if k+d>L or (not mask and k+r-h+r>L):return
        for z in nbr(a):
            if z in seen:continue
            u,v=info(z)
            assert u<=r or k+1+v>L
            if k+1+v>L:continue
            bit=0 if u<r else (1 if z[0]<=0 else 2)
            seen.add(z)
            go(z,k+1,mask|bit)
            seen.remove(z)
    go(x,0,0)
    assert paths[1]==paths[2]
    dots={x:1}
    for j in range(r):
        acc=defaultdict(int)
        for a,w in dots.items():
            for z in nbr(a):
                if info(z)[0]==j+1:acc[z]+=w
        dots=acc
    arm=sum(dots.values())
    return [paths[3],paths[3]+paths[1],sum(paths.values()),arm,arm**2]

def test():
    rows={}
    for n in range(1,12):
        z=density(n,36)
        top={1:6,2:8,3:5,4:4,5:3,6:3,7:2,8:2,9:2,10:2,11:2}[n]
        for r in range(1,top+1):
            w=explicit(n,r)
            assert w==z[r],(n,r,w,z[r])
        print(n,z[1],z[2],z[3],top,flush=True)
        rows[n]=dict(series=z,explicit=top)
    save('Lens',rows)
if __name__=='__main__':test()
