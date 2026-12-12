"""Independent numeric and dyadic-interval checks for nested first returns.
The interval branch computes the physical matrix directly from integer q=a/b.
No hidden rescaling of alpha. Spin bit 0 represents the positive state.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
from fractions import Fraction as F
from pathlib import Path
from math import exp,tanh,atanh,log
import json
import numpy as np
from scipy.optimize import brentq
from scipy.linalg import eigh

def rectangle(h,w):
    return [(i,j) for i in range(h) for j in range(w)]

shapes={
    'one':rectangle(1,1),'bond':rectangle(1,2),'row':rectangle(1,3),
    'square':rectangle(2,2),'fork':[(0,0),(-1,0),(0,1),(1,0),(0,-1)],
    '2x3':rectangle(2,3),'2x4':rectangle(2,4),'3x3':rectangle(3,3)
}

def edges(P):
    return [(i,j) for i,(a,b) in enumerate(P) for j,(c,d) in enumerate(P)
            if i<j and abs(a-c)+abs(b-d)==1]

def pinning(P,order,anchor):
    n=len(P)
    # lex = diagonal sweep by increasing x+y, then x.
    key=lambda i:(sum(P[i]),P[i])
    I=sorted(range(n),key=key)
    if order=='center':
        I.sort(key=lambda i:sum((n*u-sum(x[k] for x in P))**2 for k,u in enumerate(P[i])))
    if order=='edges':
        I.sort(key=lambda i:sum(i in e for e in edges(P)))
    if order=='reverse': I.reverse()
    if order=='shuffle':
        import random
        random.Random(150).shuffle(I)
    A={'plus':0,'minus':(1<<n)-1,'checker':sum((sum(z)%2)<<i for i,z in enumerate(P)),
       'stripe':sum((z[0]%2)<<i for i,z in enumerate(P))}[anchor]
    active=np.arange(1<<n)
    route=[]
    degrees=[]
    effective=[]
    fixed=set()
    for i in I:
        flag=((active^A)>>i)&1
        yes=np.nonzero(flag==0)[0]
        no=np.nonzero(flag==1)[0]
        route.append((yes,no))
        active=active[yes]
        neighbors=[a+b-i for a,b in edges(P) if a==i or b==i]
        degrees.append(len(neighbors))
        effective.append(len(neighbors)-2*sum(j in fixed and not ((A>>i)^(A>>j))&1 for j in neighbors))
        fixed.add(i)
    assert len(active)==1 and active[0]==A
    return route,max(degrees),max(effective)

def transfer(P,K):
    n=len(P)
    X=1.-2*((np.arange(1<<n)[:,None]>>np.arange(n))&1)
    H=np.exp((K/2)*sum((X[:,i]*X[:,j] for i,j in edges(P)),np.zeros(len(X))))
    V=np.ones((1,1))
    for i in range(n):
        t=tanh(K)
        V=np.kron(V,np.array([[1+t,1-t],[1-t,1+t]])/2)
    assert np.allclose(V.sum(axis=1),1)
    T=H[:,None]*V*H[None,:]
    alpha=eigh(T,subset_by_index=(len(T)-1,len(T)-1),eigvals_only=True)[0]
    return T,float(alpha)

def geom(X,n):
    # Geometric sum of length n, by repeated squaring.
    if n==1:
        return X,np.eye(len(X))
    p,s=geom(X,n//2)
    s=s+p@s
    p=p@p
    return (X@p,s+p) if n&1 else (p,s)

def fvalue(T,z,route,R):
    B=T*z
    with np.errstate(over='ignore',invalid='ignore'):
        for Y,N in route:
            U=B[np.ix_(Y,Y)]
            C=B[np.ix_(Y,N)]
            if R==2:
                B=U+C@C.T
            else:
                X=B[np.ix_(N,N)]
                s=geom(X,R-1)[1]
                B=U+C@s@C.T
            if not np.isfinite(B).all():
                return float('inf')
            B=(B+B.T)*0.5
    return B[0,0]

def root(T,route,R):
    # Root of F(z)=1. Does not require the Perron eigenvalue for bracketing.
    lo=0.
    hi=1/np.max(T.sum(axis=1))
    while fvalue(T,hi,route,R)<1:
        lo=hi
        hi*=1.2
    def fun(z): return min(10.,fvalue(T,z,route,R))-1.
    return float(brentq(fun,lo,hi,xtol=1e-18,rtol=1e-14))

def bound(K,D,eff,R):
    # Extended bound using final horizontal condition, a vertical cavity
    # envelope, and the exact scalar recursion.
    d=1/(1+exp(-2*K*(D+2)))
    old=1/(1-d**(R-1))
    U=K
    for _ in range(16):
        U=atanh(tanh(K)*tanh(D*K+U))
    delta=1/(1+exp(-2*(K*(eff+1)+U)))
    def fun(L):
        b=0
        for _ in range(R-1):
            b=L*(1-delta+delta*b)
            if b>=1:return b-1
        return b-1
    # Don't exit early at b>1 for brent root: clamping creates jumps.
    # Use bisection by threshold, exact up to binary rounding.
    left,right=1.,old
    for _ in range(60):
        mid=(left+right)/2
        if fun(mid)>=0:right=mid
        else:left=mid
    return old-1,right-1

def integer_matrix(P,a,b):
    n=len(P)
    E=edges(P)
    m=len(E)
    H=[]
    for x in range(1<<n):
        d=sum(((x>>i)^(x>>j))&1 for i,j in E)
        H.append(a**(m-d)*b**d)
    Q=[a**(2*(n-i))*b**(2*i) for i in range(n+1)]
    A=np.array([[u*v*Q[(x^y).bit_count()] for y,v in enumerate(H)]
                for x,u in enumerate(H)],dtype=object)
    den=(a*b)**m*(a*a+b*b)**n
    return A,den

def alpha_interval(A,den,digits=23):
    scale=10**digits
    v=np.ones(len(A),dtype=object)
    for _ in range(2500):
        w=A@v
        lo=min((x*scale)//(den*y) for x,y in zip(w,v))
        hi=max((x*scale+den*y-1)//(den*y) for x,y in zip(w,v))
        if hi-lo<=3:
            return F(lo,scale),F(hi,scale)
        # The test vector may be rescaled or rounded freely.
        v=(w*(scale**2))//max(w)+1
    raise ArithmeticError('Collatz bracket too wide')

def fixed_sign(A,den,z,route,R,ceil,bits=240):
    # Nonnegative polynomial arithmetic with fixed-point directed rounding.
    S=1<<bits
    def div(X,d):
        return (X+(d-1 if ceil else 0))//d
    B=div(A*(S*z.numerator),den*z.denominator)
    def mul(X,Y):
        return div(X@Y,S)
    for Y,N in route:
        U=B[np.ix_(Y,Y)]
        C=B[np.ix_(Y,N)]
        X=B[np.ix_(N,N)]
        Q=C.T
        for _ in range(R-2):
            Q=C.T+mul(X,Q)
        B=U+mul(C,Q)
    return int(B[0,0])-S

def certified(name,a,b,order,anchor,Rs):
    P=shapes[name]
    A,den=integer_matrix(P,a,b)
    K=log(a/b)
    T,alpha=transfer(P,K)
    assert np.max(np.abs(np.array(A/den,dtype=float)-T))<1e-12
    l,u=alpha_interval(A,den)
    assert float(l)*(1-1e-13)<alpha<float(u)*(1+1e-13)
    route,D,eff=pinning(P,order,anchor)
    out=[]
    for R in Rs:
        z=root(T,route,R)
        # Get certified endpoints by testing both rounded polynomial evaluations.
        scale=10**16
        where=round(z*scale)
        tol=300
        while True:
            z0,z1=F(where-tol,scale),F(where+tol,scale)
            if fixed_sign(A,den,z0,route,R,True)<0 and fixed_sign(A,den,z1,route,R,False)>0:
                break
            tol*=2
            if tol>=10**10:raise ValueError('endpoint check failed')
        delta=F(a,b)**(2*(D+2))
        delta=delta/(1+delta)
        assert 1<z0*l<z1*u<1/(1-delta**(R-1))
        # Check the improved threshold rigorously by rational substitution.
        q=F(a,b)
        cavity=q*q
        for _ in range(2):
            v=q**(2*D)*cavity
            cavity=(q*q*v+1)/(v+q*q)
        d=q**(2*(eff+1))*cavity
        d=d/(1+d)
        test=0
        for _ in range(R-1):
            test=z1*u*(1-d+d*test)
        assert test<1
        out.append(dict(R=R,z_lo=str(z0),z_hi=str(z1),error_lo=float(z0*l-1),error_hi=float(z1*u-1)))
    return dict(name=name,q=f'{a}/{b}',order=order,anchor=anchor,
                alpha_lo=str(l),alpha_hi=str(u),samples=out)

def run():
    exact=[
        certified('one',5,4,'lex','plus',[2,3,4,8,16]),
        certified('bond',5,4,'lex','checker',[2,4,8,16]),
        certified('row',5,4,'center','minus',[2,4,8,16]),
        certified('square',5,4,'edges','stripe',[2,4,8,16]),
        certified('fork',5,4,'center','plus',[2,4,8,16]),
        certified('2x3',5,4,'lex','plus',[2,4,8,16]),
        certified('2x3',5,4,'center','checker',[2,4,8,16]),
        certified('2x3',3,2,'shuffle','stripe',[2,4,8,16]),
    ]
    print('Certified',sum(len(e['samples']) for e in exact),'tests',flush=True)
    path=Path(__file__).with_suffix('.json')
    path.write_text(json.dumps(dict(certified=exact),indent=2)+'\n',encoding='utf8')
    near=0.221654626
    rows=[]
    for name,P in shapes.items():
        specs=[(near,'lex','plus'),(near,'center','plus'),(near,'center','checker'),
               (near,'edges','stripe'),(near,'shuffle','plus'),(0.,'lex','plus'),
               (0.08,'reverse','minus'),(0.45,'lex','plus'),(0.45,'edges','checker'),
               (0.8,'shuffle','checker')]
        cached={}
        for K,order,anchor in specs:
            if K not in cached:
                cached[K]=transfer(P,K)
            T,alpha=cached[K]
            route,D,eff=pinning(P,order,anchor)
            if name=='one' and order!='lex':continue
            samples=[]
            previous=float('inf')
            for R in [2,3,4,8,16,32]:
                z=root(T,route,R)
                err=alpha*z-1
                old,new=bound(K,D,eff,R)
                assert -2e-11<=err<=new+2e-10*max(1,new) and new<=old+2e-10
                assert err<=previous+1e-11
                previous=err
                samples.append(dict(R=R,z=z,error=err,base_bound=old,better_bound=new))
            rows.append(dict(name=name,n=len(P),K=K,alpha=alpha,D=D,eff=eff,order=order,anchor=anchor,samples=samples))
            if K==near:print(name,order,anchor,*(f"{x['error']:.5g}" for x in samples),flush=True)
        if name in ('2x3','3x3'):
            # Global spin reversal sends all-plus pins to all-minus pins.
            T,alpha=cached[near]
            for R in (2,4,8):
                p=root(T,pinning(P,'lex','plus')[0],R)
                m=root(T,pinning(P,'lex','minus')[0],R)
                assert abs(p-m)<1e-12
    path.write_text(json.dumps(dict(certified=exact,floating=rows),indent=2)+'\n',encoding='utf8')
    print('Total floating checks:',sum(len(w['samples']) for w in rows))

if __name__=='__main__':
    run()

