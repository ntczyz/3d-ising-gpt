"""Exact source correlations in a centered free or plus-wired lexicographic past."""
from fractions import Fraction
from itertools import product
from math import prod
import numpy as np

origin=(0,0,0)
directions=((1,0,0),(0,1,0),(0,0,1))
def endpoint(r,d,wire,a,b,anchor=origin):
    # Spin weights like/unlike are a/b. Vertex coordinates are x,y,z.
    points=set(product(range(-r,r+1),repeat=3))
    fixed={p for p in points if max(map(abs,p))==r} if wire else set()
    factors=[]
    def factor(scope,values):
        factors.append((tuple(scope),np.array(values,dtype=object)))
    marked={anchor,tuple(u+v for u,v in zip(anchor,directions[d]))}
    for p in sorted(points):
        for k,v in enumerate(directions):
            if (*p[::-1],k)>=(*anchor[::-1],d): continue
            q=tuple(c+e for c,e in zip(p,v))
            if q not in points: continue
            if p in fixed and q in fixed: continue  # common scalar
            if p in fixed or q in fixed:
                factor([q if p in fixed else p],[a,b])
            else:
                factor(sorted((p,q)),[[a,b],[b,a]])
    for p in marked:
        factor([p],[1,0] if p in fixed else [1,1])
    def combine(group,scope):
        value=1
        for s,f in group:
            value=value*f.reshape(tuple(2 if p in s else 1 for p in scope))
        return value
    remaining=set().union(*(set(s) for s,_ in factors))-marked
    while remaining:
        def neighbors(p):
            return set().union(*(set(s) for s,f in factors if p in s))
        p=min(remaining,key=lambda p:(len(neighbors(p)),p))
        remaining.remove(p)
        group=[g for g in factors if p in g[0]]
        factors=[g for g in factors if p not in g[0]]
        scope=sorted(set().union(*(set(s) for s,f in group)))
        value=combine(group,scope).sum(axis=scope.index(p))
        scope.remove(p)
        if scope: factors.append((tuple(scope),value))
    tab=combine(factors,sorted(marked))
    same=tab[0,0]+tab[1,1]
    diff=tab[1,0]+tab[0,1]
    return Fraction(same-diff,same+diff)

def check_surface():
    # Exhaust the 54 insertions of a 3x3x3 open cube. All 18 x- and
    # 18 y-increments separately dominate the centered radius-two gap.
    t=Fraction(9,41)
    def ratio(r,d,p):
        l=endpoint(r,d,False,25,16,p)
        u=endpoint(r,d,True,25,16,p)
        return (1+t*u)/(1+t*l)
    centers=[ratio(2,d,origin) for d in (0,1)]
    factors=[]
    for p in product(range(-1,2),repeat=3):
        for d in range(3):
            if p[d]==1: continue
            g=ratio(1,d,p)
            assert g >= (centers[d] if d<2 else 1)
            factors.append(g)
    assert len(factors)==54
    assert prod(factors)<=2**25
    print('3x3x3 surface-budget check: all 54 rational inequalities passed')

if __name__=='__main__':
    check_surface()
    from mpmath import iv
    iv.dps=45
    K=iv.mpf('0.221654626')
    q=iv.exp(2*K)
    scale=10**7
    assert q>iv.mpf(15578540)/scale and q<iv.mpf(15578541)/scale
    for d in (0,1):
        outerlo=Fraction(0)
        outerhi=Fraction(1)
        for r in (1,2):
            lo=endpoint(r,d,False,15578540,scale)
            hi=endpoint(r,d,True,15578541,scale)
            assert outerlo<=lo<=hi<=outerhi
            outerlo,outerhi=lo,hi
            print('xy'[d],r,lo.numerator*10**9//lo.denominator,
                  -((-hi.numerator*10**9)//hi.denominator),'units 1e-9',flush=True)

