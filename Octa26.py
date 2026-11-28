"""Exact conditional replication for a symmetric 3x3x2 Ising box."""
from itertools import product
from fractions import Fraction as F

points=list(product(range(-1,2),range(-1,2),range(2)))
left=[p for p in points if p[0]<p[1]]
wall=[p for p in points if p[0]==p[1]]
def adjacent(p,q):
    return sum(abs(a-b) for a,b in zip(p,q))==1
def weighted(s,edges,t):
    v=1
    for p,q in edges:
        w=t if min(sum(p),sum(q))==-1 and max(sum(p),sum(q))==0 else (25,16)
        v*=w[0] if s[p]==s[q] else w[1]
    return v
def audit(t):
    x,y=(-1,0,0),(-1,0,1)
    candidates=left+wall
    ew=[(p,q) for i,p in enumerate(wall) for q in wall[:i] if adjacent(p,q)]
    eh=[(p,q) for i,p in enumerate(candidates) for q in candidates[:i]
        if adjacent(p,q) and (p in left or q in left)]
    core=[(p,q) for p,q in eh if p in left and q in left]
    z=c=0
    for a in product((-1,1),repeat=len(left)):
        s=dict(zip(left,a))
        v=weighted(s,core,t)
        z+=v
        c+=v*s[x]*s[y]
    free=F(c,z)
    total=pair=mirrorx=mirrory=0
    for eta in product((-1,1),repeat=len(wall)):
        b=dict(zip(wall,eta))
        wb=weighted(b,ew,t)
        z=mx=my=c=0
        for a in product((-1,1),repeat=len(left)):
            s=b|dict(zip(left,a))
            v=weighted(s,eh,t)
            z+=v
            mx+=v*s[x]
            my+=v*s[y]
            c+=v*s[x]*s[y]
        assert F(c,z)-F(mx*my,z*z)<=free
        total+=wb*z*z
        pair+=wb*z*c
        mirrorx+=wb*mx*mx
        mirrory+=wb*my*my
    gap=F(pair,total)-free
    bound=F(mirrorx+mirrory,2*total)
    assert 0<=gap<=bound
    print(t,float(gap),float(bound))
if __name__=='__main__':
    for ratio in [(1,1),(5,4),(25,16)]:
        audit(ratio)
