"""Independent computation of one exceptional cut at the first vertical
degree. Uses only binomial coefficients. n=r-1 and l=R-r. All quantities
in one quadrant except the central case. The uniform answer is 4 times
the quadrant contribution. No reads from the local tile enumeration.
"""
from math import comb
from functools import lru_cache
def b(n,k):
    return comb(n,k) if 0<=k<=n else 0
def A(n,d):
    return b(2*n,n-d)
@lru_cache(None)
def W(n,d):
    d=abs(d)
    if d>n:return 0
    if not d:return 4**n-2*A(n,0)+int(n==0)
    return 2*(d*(A(n,d)+2*sum(A(n,j) for j in range(d+1,n+1)))-A(n,d))
def axis(n,d):
    return 0 if d<=0 else 2*((n-1)*b(n,d)-b(n,d+1))
def across(n,d):
    return 0 if d<0 else 2*(n*(n-1)*b(n,d)-d*b(n,d+1)-(d+1)*b(n,d+2))

def arrays(n,d):
    assert n>=1 and d>=0
    m=n+1
    T=sum(A(n,d+j) for j in (-2,-1,1,2))-b(m,d-1)+n*(
                b(m,d)+b(m,d+1)+b(m,n+d)+b(m,m+d))
    D=2*A(m,d)+b(m,d+1)+b(m,n+d)
    U=None
    if d:
        U=sum(W(n,d+j) for j in (-2,-1,1,2))-axis(n,d-1)-axis(n,d-2)+(
                 across(n,d-1)+2*across(n,d)+across(n,d+1)+int(d==1)*across(n,0))
    return T,D,U
def terminal(n):
    return (10*(A(n,2)+n*n)+2*(A(n,0)-1)+4*A(n,1)+4*n+
                  2*(W(n,2)+across(n,1)))
def correction(n,d):
    if d==1:
        return -4*(6*A(n,0)-2+10*A(n,1)+8*n)-2*(2*W(n,0)+4*W(n,1)+4*axis(n,1))
    if d==2:
        return -4*(2*A(n,0)-2)-4*W(n,0)
    return 0
def first(l,d):
    return d*A(l,d)//l if l else int(d==0)
def last(l):
    return 4**l-A(l,0)
@lru_cache(None)
def Z(l,d):
    return (2*l-1)*first(l,d)+sum(first(i,d)*last(l-i) for i in range(1,l))
def single(n,l):
    if not n:return -16*first(l,1)
    if not l:return 4*terminal(n)
    s=2*(arrays(n,0)[0]*last(l)-2*n)
    for d in range(1,min(l,n+1)+1):
        T,D,U=arrays(n,d)
        s+=(4*(U+6*T+D)+correction(n,d))*first(l,d)+4*T*Z(l,d)
    return 4*s
def series(R):
    return [single(n,R-1-n) for n in range(R)]
if __name__=='__main__':
    for R in range(1,11):
        vals=series(R)
        print(R,vals,sum(vals))


def closed(R):
    assert R>=1
    p=8*R**3+18*R**2+4*R+12
    assert p%3==0
    return 4*(2*R*4**R-8*R*A(R-1,0)+16*A(R,0)-3*A(R+1,0)-p//3)
