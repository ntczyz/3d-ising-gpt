"""Exact positive-octant caps and three overlapping stars. Coefficients use q=exp(-2K)."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


def level(h):
    return [(i,j,h-i-j) for i in range(h+1) for j in range(h+1-i)]


def masks(src,dst):
    return [sum(1<<i for i,p in enumerate(src) if sum(abs(x-y) for x,y in zip(p,z))==1)
            for z in dst]


def cap(h,q):
    # Condition on the middle layers; sum out each endpoint of the first and last layers.
    middle=sum((level(k) for k in range(2,h)),[])
    lo=masks(middle,level(1))
    hi=masks(middle,level(h))
    edges=[(i,j) for i,p in enumerate(middle) for j,z in enumerate(middle[:i])
           if sum(abs(x-y) for x,y in zip(p,z))==1]
    a,b=q.numerator,q.denominator
    @cache
    def weights(d,k):
        x,y=a**k*b**(d-k),a**(d-k)*b**k
        return x+y,x-y
    Z=C=0
    for s in range(1<<len(middle)):
        n=sum(((s>>i)^(s>>j))&1 for i,j in edges)
        above=a**n*b**(len(edges)-n)*prod(weights(m.bit_count(),(m&s).bit_count())[0] for m in hi)
        ls=[weights(m.bit_count(),(m&s).bit_count()) for m in lo]
        Z+=above*prod(v for v,_ in ls)
        C+=above*ls[0][1]*ls[1][1]*ls[2][0]
    return F(C,Z)


def cube(t):
    return (t**2+4*t**4+3*t**6)/(1+3*t**4+4*t**6)


def star_coefficients(odd):
    stars=[(0,3,4),(1,3,5),(2,4,5)]
    hist=Counter()
    for chosen in product(*[[i for i in range(8) if i.bit_count()%2==a] for a in odd]):
        mask=k=0
        for row,bits in zip(stars,chosen):
            k+=bits.bit_count()
            for i,v in enumerate(row):
                if bits>>i&1: mask^=1<<v
        hist[mask,k]+=1
    return hist


def tail3():
    # Index diagonal tips x2,y2,z2 first and common tips xy,xz,yz next.
    rows=[(0,3),(0,4),(1,3),(1,5),(2,4),(2,5),(3,4,5)]
    h=Counter({(0,0):1})
    for row in rows:
        g=h.copy()
        for i,v in enumerate(row):
            for w in row[:i]:
                for (s,k),n in h.items(): g[s^(1<<v)^(1<<w),k+2]+=n
        h=g
    return h


if __name__=="__main__":
    for p in [(0,0,0),(1,1,0)]:
        h=star_coefficients(p)
        assert {k:n for (s,k),n in h.items() if s==63}=={6:2}
    tail=tail3()
    print("six-source numerator",sorted((k,v) for (s,k),v in tail.items() if s==63))
    for parity in ((0,0,0),(1,1,0)):
        A=star_coefficients(parity)
        hist=Counter()
        for (s,k),a in A.items():
            for j in range(15): hist[k+j]+=a*tail[s,j]
        print("cap3 polynomial",sorted((k,v) for k,v in hist.items() if v))
    for t in (F(211,1000),F(5,23)):
        ds=[cube(t),cap(3,(1-t)/(1+t)),cap(4,(1-t)/(1+t))]
        for d in ds:
            x=t*t*d
            test=(F(119,25)*t)**4*(1+x)**2/(1+3*x)**3
            print(str(t),float(d),float(test)**.25, "contracts",test<1)
