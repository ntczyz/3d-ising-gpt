"""Certified bounds for the plus phase on the simple cubic lattice.

Index 0 of u and v is empty. Rows are dictionaries degree -> coefficient
in x = exp(-4K). A longer exact table may be supplied to evaluate().
"""
from fractions import Fraction as Q
from collections import Counter
from pathlib import Path
from math import isqrt
import json

root=Path(__file__).resolve().parents[1]

def legacy():
    # Round 196 input row = [y^j] (1-U), ascending in x.
    p=root/'proof196'/'Cubic196.json'
    lines=json.loads(p.read_bytes())['input']
    u=[{}]
    for j,line in enumerate(lines,1):
        assert line[0]==0
        poly={}
        for k,b in enumerate(line[1:],1):
            if b:
                c,r=divmod(3*j*b,4*k)
                assert not r
                poly[k]=c
        u.append(poly)
    return u

def neighbour(u):
    # (1-sum u_j y^j) sum v_j y^j = sum x*u'_j/(3j) y^j
    v=[{}]
    for j in range(1,len(u)):
        c=Counter()
        for k,b in u[j].items():
            c[k],r=divmod(k*b,3*j)
            assert not r, (j,k,b)
        for i in range(1,j):
            for a,b in u[i].items():
                for e,f in v[j-i].items():
                    c[a+e]+=b*f
        v.append({k:b for k,b in c.items() if b})
    return v

def window(u,x,r,n):
    assert 0<r<1 and 0<=x<=1 and 1<n<=len(u)
    return 1-r**(2*n)-2*sum((r**j-r**(2*n-j))*sum(
        b*x**k for k,b in u[j].items()) for j in range(1,n))

def pair(u,v,x,r,n):
    den=(1+r**n)**2
    A=window(u,x,r,n)/den
    B=window(v,x,r,n)/den
    assert 0<=A<=1 and 0<=B<=1
    return A, (1+A)*B-A

def ceilroot(x,k,bits=60):
    x=Q(x)
    assert x>=0 and k>0 and bits>=0
    d=1<<bits
    hi=d
    while hi**k*x.denominator < x.numerator*d**k:
        hi*=2
    lo=-1
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k*x.denominator >= x.numerator*d**k:
            hi=m
        else:
            lo=m
    return Q(hi,d)

def floorroot(x,k,bits=60):
    u=ceilroot(x,k,bits)
    return u if u**k==x else u-Q(1,1<<bits)

def setup(j):
    assert j>=2
    n=2**j
    r=1-Q(j,n)
    g=isqrt((n-j)//j)
    theta=1+Q(1,g)
    return n,r,theta

def evaluate(u,x,n,r,theta,*,v=None,w=None,bits=60):
    """Unconditional rational interval at rational x for given exact coefficients.
    w is the optional analogous list of pinned-site coefficients.
    The radius and field shift may be freely chosen subject to the checks.
    """
    x,r,theta=map(Q,(x,r,theta))
    assert 0<=x<=1 and 0<r<1 and theta>1
    if v is None: v=neighbour(u[:n])
    if w is None: w=u
    X=min(1,x*theta**2)
    a=r**n
    width=4*a/(1+a)**2
    b=2*a/(1+a)
    A,T=pair(u,v,x,r,n)
    _,L=pair(u,v,X,r,n)
    cost=(1-r)*theta/(3*r*(theta-1))
    cap=T-L+3*width+cost
    assert cap>=0
    U=min(1,A+width)
    alpha=ceilroot(243*cap/2,3,bits)
    mlo=floorroot(max(0,A*A-alpha),2,bits)
    eps=min(U-mlo,ceilroot(243*cap/2,6,bits))
    S=window(w,x,r,n)/(1+a)**2
    assert 0<=S<=1
    interval=max(0,S-eps),min(1,S+width)
    return dict(A=A,T=T,L=L,cap=cap,charge=cost,eps=eps,
                polynomial=S+b,err=b+eps,
                magnetization=(max(mlo,A-eps),U),pinned=interval,
                bond=(max(0,L-width-cost),min(1,T+2*width)))
