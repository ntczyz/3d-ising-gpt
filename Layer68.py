"""Exact principal-log jet and dimer trial checks, with an independent spin transfer."""
from fractions import Fraction as F
from math import comb


def check(rows,cols):
    n=rows*cols
    states=range(1<<n)
    edges=[(i,i+1) for i in range(n) if i%cols+1<cols]+[(i,i+cols) for i in range(n-cols)]
    weights=[2**(len(edges)-sum(((s>>a)^(s>>b))&1 for a,b in edges)) for s in states]
    z=sum(weights)
    c=[F(sum((-1)**((s&a).bit_count())*w for s,w in enumerate(weights)),z) for a in states]
    pairs,quads,sixes=([a for a in states if a.bit_count()==k] for k in (2,4,6))
    def cov(a,b):
        return c[a^b]-c[a]*c[b]
    s,b,h=(sum(c[a]**2 for a in group) for group in (pairs,quads,sixes))
    y={a:sum(cov(a,p)*c[p] for p in pairs) for a in pairs}
    p=sum(c[a]*y[a] for a in pairs)
    r=sum(c[a]*cov(a,v)*c[v] for a in pairs for v in quads)
    t=sum(v*v for v in y.values())
    coeff=h+2*r+t-2*s*p-s*b+s**3/3
    # Difference of successive finite logs stabilizes at order 6 once all
    # connected placements on up to three consecutive interfaces fit.
    polys=[[sum((-1)**j*comb(h,j)*comb(n-h,k-j) for j in range(k+1)
                  if j<=h and k-j<=n-h) for k in range(7)] for h in range(n+1)]
    v=[[w]+[0]*6 for w in weights]
    logs=[]
    for length in range(2,6):
        out=[]
        for i in states:
            w=[0]*7
            for j in states:
                g=polys[(i^j).bit_count()]
                for k in range(7):
                    w[k]+=sum(g[a]*v[j][k-a] for a in range(k+1))
            out.append([weights[i]*x for x in w])
        v=out
        jet=[F(sum(w[k] for w in v),z**length) for k in (2,4,6)]
        logs.append(jet[2]-jet[0]*jet[1]+jet[0]**3/3)
    assert logs[-1]-logs[-2]==coeff
    # A matching of adjacent sites across the two rows.
    u,amp=F(1,3),F(1,6)
    ds=[(1<<i)|(1<<(cols+i)) for i in range(cols)]
    subsets=[sum(d for j,d in enumerate(ds) if m>>j&1) for m in range(1<<cols)]
    numerator=sum((amp*u)**((a.bit_count()+g.bit_count())//2)*c[a^g]
                  for a in subsets for g in subsets)
    from math import prod
    direct=sum(w*prod((1+amp*u*(-1)**((spin&d).bit_count()))**2 for d in ds)
               for spin,w in enumerate(weights))/z
    assert numerator==direct
    def matchings(left):
        if not left:
            yield []
            return
        i=min(left)
        for a,b in edges:
            if i not in (a,b):
                continue
            other=a+b-i
            if other in left:
                for tail in matchings(left-{i,other}):
                    yield [(1<<i)|(1<<other)]+tail
    from collections import defaultdict
    from functools import reduce
    from operator import or_
    trial=defaultdict(F)
    covers=list(matchings(set(range(n))))
    for cover in covers:
        for mask in range(1<<len(cover)):
            source=reduce(or_,(v for j,v in enumerate(cover) if mask>>j&1),0)
            trial[source]+=amp**mask.bit_count()
    norm=sum(x*x for x in trial.values())
    ray=sum(x*y*u**((i.bit_count()+j.bit_count())//2)*c[i^j]
            for i,x in trial.items() for j,y in trial.items())/norm
    cross=sum(w*sum(prod(1+amp*u*(-1)**((spin&d).bit_count()) for d in cover)
                    for cover in covers)**2 for spin,w in enumerate(weights))/z
    assert ray*norm==cross
    return coeff, numerator/(1+amp**2)**cols, ray


if __name__=='__main__':
    for size in ((2,2),(2,3)):
        print(size,*check(*size))
