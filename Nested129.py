"""Positive overlap recursion and signed two-point readout on one open cube."""
from functools import cache
from math import expm1, log1p, sqrt
from fractions import Fraction

edges = [(i,i^(1<<d)) for i in range(8) for d in range(3) if not (i>>d)&1]
full=255
@cache
def components(v):
    rem=v
    count=0
    while rem:
        seen=rem&-rem
        while True:
            grown=seen
            for i,j in edges:
                if seen>>i&1: grown|=v&(1<<j)
                if seen>>j&1: grown|=v&(1<<i)
            if grown==seen: break
            seen=grown
        rem^=seen
        count+=1
    return count

@cache
def cuts(v):
    out=[]
    s=v
    while True:
        t=v^s
        k=sum(((s>>i)&(t>>j)&1) + ((s>>j)&(t>>i)&1) for i,j in edges)
        out.append((s,t,k))
        if not s: break
        s=(s-1)&v
    return out

def run(r,source=3):
    weight=Fraction(r)
    z=sum(weight**k for _,_,k in cuts(full))
    c=sum((-1)**((s&source).bit_count())*weight**k for s,_,k in cuts(full))/z
    assert c>=0
    f=float(weight)
    for n in range(1,7):
        @cache
        def approx(v,j):
            if j==n: return float(1<<components(v))
            return sqrt(sum(f**((1<<j)*k)*approx(s,j+1)*approx(t,j+1) for s,t,k in cuts(v)))
        terms=[(s,f**k*approx(s,1)*approx(t,1)) for s,t,k in cuts(full)]
        raw=sum((-1)**((s&source).bit_count())*p for s,p in terms)/sum(p for _,p in terms)
        estimate=sqrt(max(0,raw))
        per_site=log1p(f**(1<<n))/(1<<n)
        moment_bound=sqrt(min(2,2*expm1(16*per_site)))
        assert abs(float(c)-estimate) <= moment_bound+1e-12
        assert -1e-13<= float(z)/approx(full,0)-1<=expm1(8*per_site)+1e-13
        print(n, f'{estimate:.12f}', f'{abs(float(c)-estimate):.3g}',f'{moment_bound:.3g}')
    print("exact correlation",c)
if __name__=="__main__": run(Fraction(16,25))
