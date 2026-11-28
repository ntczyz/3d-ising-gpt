"""Width recursion for normalized free slabs and renewal moments, exact rationals."""
from fractions import Fraction as Q
from PlaneRenewal120 import system
from functools import reduce
from math import gcd

def slabs(h,l,W,t):
    area=h*l;mask=range(1<<area)
    edges=[(i,i+l) for i in range(area-l)]+[(i,i+1) for i in range(area) if i%l+1<l]
    plus=t.denominator+t.numerator;minus=t.denominator-t.numerator
    a=[1]*len(mask);out=[];den=1
    for w in range(W):
        for x in mask:
            broken=sum(((x>>i)^(x>>j))&1 for i,j in edges)
            a[x]*=plus**(len(edges)-broken)*minus**broken
        den*=2**area*t.denominator**len(edges)
        out.append(Q(sum(a),den))
        if w+1<W:
            for i in range(area): a=[plus*z+minus*a[x^(1<<i)] for x,z in enumerate(a)]
            den*=t.denominator**area
    return out

def renewal(h,W,n,t):
    tables=[slabs(h,l,W,t) for l in range(1,n+2)]
    for j in range(W):
        R=[Q(1)]+[tables[k][j]/tables[0][j]**(k+1) for k in range(1,n+1)]
        B=[Q(0)]
        for k in range(1,n+1):B.append(R[k]-sum(B[i]*R[k-i] for i in range(1,k)))
        yield R,B

def lower(B):
    # numerical presentation only; renewal coefficients themselves are exact.
    p=list(map(float,B[1:])); lo=1;hi=max(2,2*max(v**(1/i) for i,v in enumerate(p,1)))
    for _ in range(70):
        mid=(lo+hi)/2
        if sum(v/mid**i for i,v in enumerate(p,1))>1:lo=mid
        else:hi=mid
    return (lo+hi)/2

if __name__=='__main__':
    t=Q(11,50);h=2;n=4
    for W,(R,B) in enumerate(renewal(h,20,n,t),1):
        if W<=4:
            ss,g,Z,A,Ad,v,den=system(h,W,t,t)
            for i in range(1,n+1):
                mu=Q(sum(g[j]*z for j,z in zip(ss,v)),Z*den)
                assert B[i]==mu+(i==1)
                v=A@v;den*=Ad
        if W in [2,3,4,10,20]:
            from math import log,log1p
            f=log(lower(B))/(h*W)
            hi=(n*f+log1p(float(t)))/(n+1)
            print(W,'log(lower root)/area',f,'upper',hi,'log slab per interface per site',log(float(R[n]))/(h*W*n))
