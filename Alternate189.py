"""Upper cylinders. The core always has radius R. On even layers
exterior spins are pinned. On odd layers one or two extra shells are
free. All unreleased exterior spins carry positive boundary conditions.
Cycle contraction is an integer computation with matrices of order two.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from Cylinder189 import spinweight,grid,sweep,bracket
from Build189 import save

def ring(n):
    return [(n-i,i) for i in range(n)]+[(-i,n-i) for i in range(n)]+[
        (-n+i,-i) for i in range(n)]+[(i,-n+i) for i in range(n)]

def near(a,b):
    return abs(a[0]-b[0])+abs(a[1]-b[1])==1

def collar(R,t,depth):
    pts=grid(R)
    if not depth:return spinweight(pts,t,True)
    assert depth in (1,2)
    B,C=ring(R+1),ring(R+2)
    index={v:i for i,v in enumerate(pts)}
    unary=spinweight(pts,t,False)
    p,q=t.numerator,t.denominator
    W=[q+p,q-p]
    adj=[[index[v] for v in pts if near(v,a)] for a in B]
    leaves=[0]*len(B)
    links=[0]*len(B)
    for a in C:
        nb=[i for i,v in enumerate(B) if near(a,v)]
        if len(nb)==1:
            leaves[nb[0]]+=1
        else:
            assert len(nb)==2
            i,j=nb
            if (i+1)%len(B)!=j:i,j=j,i
            assert (i+1)%len(B)==j
            links[i]+=1
    assert all(h==1 for h in links)
    assert sum(leaves)==4
    one=[sum(W[z]**5*W[z^i] for z in (0,1)) for i in (0,1)]
    two=[[sum(W[z]**4*W[z^i]*W[z^j] for z in (0,1)) for j in (0,1)] for i in (0,1)]
    for m in range(1<<len(pts)):
        moves=1
        a,b,c,d=1,0,0,1
        for i,ids in enumerate(adj):
            x=prod(W[(m>>h)&1] for h in ids)
            y=prod(W[1-((m>>h)&1)] for h in ids)
            if depth==1:
                moves*=x*W[0]**(6-len(ids))+y*W[1]**(6-len(ids))
            else:
                x*=W[0]**2*one[0]**leaves[i]
                y*=W[1]**2*one[1]**leaves[i]
                e,f=x*two[0][0],x*two[0][1]
                g,h=y*two[1][0],y*two[1][1]
                a,b,c,d=a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
        unary[m]*=moves if depth==1 else (a+d)
    return unary

def direct_collar(t):
    # At radius zero the released shells have 4+8 spins.
    B,C=ring(1),ring(2)
    side=B+C
    p,q=t.numerator,t.denominator
    W=[q+p,q-p]
    edges=[(i,j) for i in range(4) for j in range(4,12) if near(side[i],side[j])]
    ret=[]
    for central in (0,1):
        val=0
        for x in product((0,1),repeat=12):
            v=prod(W[x[i]^x[j]] for i,j in edges)
            v*=prod(W[central^x[i]] for i in range(4))
            v*=prod(W[x[i]]**2 for i in range(4))
            v*=prod(W[x[i]]**(6-sum(near(side[i],a) for a in B)) for i in range(4,12))
            val+=v
        ret.append(val)
    assert ret==collar(0,t,2)

def apply(w,x,a,b):
    return sweep([i*j for i,j in zip(w,x)],a,b)
def certify(w0,w1,t):
    n=len(w0).bit_length()-1
    p,q=t.numerator,t.denominator
    a,b=q+p,q-p
    def norm(v):
        high=max(v)
        return [(i*10**40+high//2)//high for i in v]
    z0,z1=norm(w0),norm(w1)
    v=[10**40]*len(w0)
    for steps in range(1,180):
        y=norm(apply(z1,norm(apply(z0,v,a,b)),a,b))
        if max(abs(j-k) for j,k in zip(y,v))<=10**10:break
        v=y
    assert min(v)>0
    v1=apply(w0,v,a,b)
    mv=apply(w1,v1,a,b)
    top=bottom=0
    for i in range(1,len(v)):
        if mv[i]*v[top]>mv[top]*v[i]:top=i
        if mv[i]*v[bottom]<mv[bottom]*v[i]:bottom=i
    gap=F(mv[top]*v[bottom],mv[bottom]*v[top])-1
    delta=gap*F(a,b)**n
    assert 0<=delta<1
    err=2*(1-(1-delta)**2)
    z=[x*u for x,u in zip(w0,v)]
    z1=[x*u for x,u in zip(w1,v1)]
    s=sweep([(-x if i&1 else x) for i,x in enumerate(z1)],a,b)
    den=sum(x*y for x,y in zip(z,mv))
    num=sum(x*y*(-1 if i&1 else 1) for i,(x,y) in enumerate(zip(z,s)))
    value=F(num,den)
    return dict(iterations=steps,denominator=10**16,
        lower=bracket(value-err)[0],upper=bracket(value+err)[1],
        error_upper_1e30=bracket(err,30)[1])
def run():
    t=F(109,500)
    direct_collar(t)
    rows=[]
    for R in (0,1,2):
        w=collar(R,t,0)
        row=[certify(w,collar(R,t,k),t) for k in (0,1,2)]
        for k in (1,2):assert row[k]['upper']<=row[k-1]['lower']
        print(R,[x['upper'] for x in row],flush=True)
        rows.append(row)
    save('Alternate',dict(t=str(t),data=rows))
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    run()
