"""Exact forward probability mass on a finite bipartite graph, in powers of t.
No input from the local moment recursion or the path prediction.
"""
from itertools import product
from math import comb
from CheckOrbit190 import save

def add(x,y,k=1):
    return [i+k*j for i,j in zip(x,y)]
def mul(x,y):
    return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(len(x))]
def scale(x,c):
    return [i*c for i in x]
def powr(x,n):
    a=[1]+[0]*(len(x)-1)
    for _ in range(n):a=mul(a,x)
    return a
def divide(x,y):
    u=[]
    for i,v in enumerate(x):
        w=v-sum(y[j]*u[i-j] for j in range(1,i+1))
        assert w%y[0]==0
        u.append(w//y[0])
    return u
def expq(n):
    return [1]+[2*(-1)**i for i in range(1,n+1)]

def jump(q,D,j,fast):
    if not fast:
        return scale(powr(q,j),2)
    return add(scale(powr(q,j),3),powr(q,D+j),-1)

def grid(shape):
    pts=list(product(*(range(w) for w in shape)))
    nb=[[j for j,y in enumerate(pts) if sum(abs(u-v) for u,v in zip(x,y))==1] for x in pts]
    side=[sum(x)%2 for x in pts]
    assert side[0]==0 and side[1]==1 and 1 in nb[0]
    return side,nb
def energy(q,nb):
    n=len(nb)
    d=[0]*len(q);p=[0]*len(q)
    for a in range(1<<n):
        m=sum(((a>>u)^(a>>v))&1 for u,row in enumerate(nb) for v in row if v>u)
        w=powr(q,m)
        d=add(d,w)
        p=add(p,w,1 if ((a^(a>>1))&1)==0 else -1)
    return divide(p,d)

def pairs(nb,side,halves):
    # Backwards. For the first update only endpoint 1 is active, then both.
    data={(0,1):1}
    for _ in range(halves):
        new={}
        for (i,j),w in data.items():
            for a in ([i] if _==0 else nb[i]):
                for b in nb[j]:
                    if a!=b:new[a,b]=new.get((a,b),0)+w
        data=new
    return sum(data.values())

def finite(shape,r=4,fast=True,times=2,graph=None,extra=0):
    K=4*r+1+extra
    q=expq(K)
    side,nb=grid(shape) if graph is None else graph
    N=len(nb)
    u=powr(q,0)
    vals=[u]+[[0]*len(q) for a in range(1,(1<<N))]
    denom=1
    corr=[]
    for k in range(1,r+1):
        for color in [0,1]:
            for i in range(N):
                if side[i]!=color:continue
                D=len(nb[i])
                w=[jump(q,D,j,fast) for j in range(D+1)]
                for _ in range(times):
                    for a in range(1<<N):
                        if (a>>i)&1:continue
                        b=a^(1<<i)
                        j=sum(1-((a>>v)&1) for v in nb[i])
                        d=add(mul(vals[b],w[D-j]),mul(vals[a],w[j]),-1)
                        vals[a]=add(scale(vals[a],4),d)
                        vals[b]=add(scale(vals[b],4),d,-1)
                    denom*=4
        total=[sum(w) for w in zip(*vals)]
        assert total==scale(u,denom)
        raw=[sum((-x if ((a^(a>>1))&1) else x) for a,x in enumerate(w)) for w in zip(*vals)]
        assert all(v%denom==0 for v in raw)
        corr.append([v//denom for v in raw])
    c=energy(q,nb)
    out=[]
    for k,a in enumerate(corr,1):
        err=add(a,c,-1)
        assert not any(err[:4*k-1])
        pred=pairs(nb,side,2*k)
        if (fast and times>=2) or (not fast and times>=3):
            assert err[4*k-1]==pred
        out.append(dict(sweeps=k,leading=err[4*k-1],walk=pred,series=a))
    return dict(graph=shape,base='accelerated' if fast else 'half',times=times,static=c,rows=out)

def first(n,m,fast=True,times=2):
    # Infinite lattice after one complete sweep. Before the white site update
    # all black sites are independent. Keep their exact integer mass.
    D=2*n
    q=expq(m)
    u=powr(q,0)
    def prob(j):
        w=jump(q,D,j,fast)
        z=add(scale(u,4),add(w,jump(q,D,D-j,fast)),-1)
        h=[0]*len(q)
        for i in range(times):
            h=add(mul(z,h),scale(w,4**i))
        return h
    a=prob(D)
    b=add(scale(u,4**times),a,-1)
    num=[0]*len(q)
    for j in range(D+1):
        sign=(comb(D-1,j-1) if j else 0)-comb(D-1,j)
        temp=mul(powr(b,j),powr(a,D-j))
        num=add(num,mul(temp,add(scale(u,4**times),prob(j),-2)),sign)
    den=4**(times*(D+1))
    assert all(x%den==0 for x in num)
    return [x//den for x in num]

def test():
    direct=[]
    for mode in [(True,1),(True,2),(False,3)]:
        for shape in [(5,),(2,3),(2,2,2)]:
            g=finite(shape,4,*mode)
            direct.append(g)
            print(mode,shape,[r['leading'] for r in g['rows']],flush=True)
    infinite=[]
    for n in range(1,9):
        D=2*n
        same=first(n,11,True,1)
        twice=first(n,11,True,2)
        third=first(n,11,False,3)
        avoid=(D-1)*D**2-(2*D-3)
        alpha=D*(3*D-1)//2
        assert twice[:4]==third[:4]==[0,1,0,D-2+avoid]
        assert same[:4]==[0,1,0,D-2+avoid+(D-1)*(alpha-D+1)]
        infinite.append(dict(dimension=n,one=same,two=twice,three_slow=third))
    save('Sweep',dict(finite=direct,first=infinite))
if __name__=='__main__':test()
