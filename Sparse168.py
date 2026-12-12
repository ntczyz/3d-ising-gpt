"""Geometric dependency count for the A_x slope family.
Masks are physical x,y,z-coordinate tuples, prior to the circular port ordering.
"""
from collections import Counter
from functools import reduce
from operator import xor
from fractions import Fraction as Q
from itertools import product
import json
from math import prod
from pathlib import Path
from random import Random
from Axis166 import generators, grid,rank

C,S=Q(5,4),Q(3,4)  # exp(4K)=2


def components(n,p,edges):
    parent=list(range(n+p))
    def root(a):
        while parent[a]!=a:
            parent[a]=parent[parent[a]]
            a=parent[a]
        return a
    for j,k in edges:
        parent[root(j)]=root(n+k)
    out=Counter()
    for a in range(n+p):
        out[root(a)] |= 1<<a
    return list(out.values())


def nullity(shape,selected):
    m,n,p=shape
    constraints=[(1<<n)-1]
    cycles=0
    for i in range(m):
        edges=[(j,k) for u,j,k in selected if u==i]
        comps=components(n,p,edges)
        cycles+=len(edges)-n-p+len(comps)
        constraints.extend(comps)
    return cycles+n+p-rank(constraints)


def dependent(rows):
    piv={}
    out=[]
    for i,r in enumerate(rows):
        d=1<<i
        while r:
            h=r.bit_length()
            if h not in piv:
                piv[h]=r,d
                break
            s,w=piv[h]
            r^=s
            d^=w
        if not r:
            out.append(d)
    return out


def slope_rows(shape):
    labels,G=generators(shape)
    slopes={(i,j,k):G[2*i,2*j,2*k]^G[2*i+1,2*j,2*k] for i,j,k in grid(shape)}
    return len(labels),slopes


def transfer(rows,negative):
    """Exact high-temperature sum over the dependency basis, divided by kernel size."""
    basis=dependent(rows)
    total=Q(0)
    for s in range(1<<len(basis)):
        b=reduce(xor,(d for i,d in enumerate(basis) if s>>i&1),0)
        r=b.bit_count()
        total+=(-1)**((b&negative).bit_count())*S**r*C**(len(rows)-r)
    return total


def check_rank(shape):
    m,n,p=shape
    D,slopes=slope_rows(shape)
    full=(m-1)*(n+p-1)+1
    assert rank(slopes.values())==full
    rng=Random(168)
    counts=Counter()
    sets=range(1<<len(slopes)) if len(slopes)<=12 else [
        rng.getrandbits(len(slopes)) for _ in range(128)]
    for pattern in sets:
        active=[point for i,point in enumerate(slopes) if pattern>>i&1]
        nu=nullity(shape,active)
        assert len(active)-rank(slopes[pos] for pos in active)==nu
        counts[nu]+=1
    return dict(shape=shape,dimension=D,all_ax_rank=full,patterns=sum(counts.values()),
                deficiency_histogram=dict(sorted(counts.items())))


def masks(shape):
    m,n,p=shape
    for word in range(1<<((m-1)*(n-1)*p)):
        active=set()
        for b,(i,j,k) in enumerate(grid((m-1,n-1,p))):
            if word>>b&1:
                active.symmetric_difference_update({(i,j,k),(m-1,j,k),
                                                    (i,n-1,k),(m-1,n-1,k)})
        yield active


def base(shape,active):
    m,n,p=shape
    f={(i,j,k):sum((x,y,k) in active for x in range(i) for y in range(j))%2
       for i,j,k in grid(shape)}
    state={}
    for i,j,k in grid(shape):
        for a,b,c in grid((2,2,2)):
            state[2*i+a,2*j+b,2*k+c]=int(b==0 and a==c)^f[(i+a)%m,(j+b)%n,k]
    negative=0
    sides=tuple(2*l for l in shape)
    for d in (0,1):
        for v in grid(shape):
            h=0
            for a in grid((2,2,2)):
                point=tuple((2*i+d+b)%L for i,b,L in zip(v,a,sides))
                if state[point]:
                    h^=8+a[0]+2*a[1]+4*a[2]
            assert h==(1 if not d and v in active else 5)
    for i,(x,y,z) in enumerate(sorted(active)):
        negative|=(state[2*x,2*y,2*z]^state[2*x+1,2*y,2*z])<<i
    return state,negative


def column_info(shape,active):
    m,n,p=shape
    counts=Counter((j,k) for i,j,k in active)
    forest=len(counts)==n+p-len(components(n,p,counts))
    return forest,sum(a==m for a in counts.values())


def forest_value(m,count,full,c=C,s=S):
    return c**(count-m*full)*((c**m+s**m)**full+(c**m-s**m)**full)/2


def check_active(shape):
    D,slopes=slope_rows(shape)
    counts=Counter()
    for active in masks(shape):
        _,neg=base(shape,active)
        rows=[slopes[v] for v in sorted(active)]
        nu=len(rows)-rank(rows)
        assert nu==nullity(shape,active)
        forest,full=column_info(shape,active)
        if forest:
            assert nu==max(full-1,0)
            assert transfer(rows,neg)==forest_value(shape[0],len(rows),full)
        counts[forest,nu]+=1
    return dict(shape=shape,cases=sum(counts.values()),distribution=[
        dict(forest=f,nu=nu,num=n) for (f,nu),n in sorted(counts.items())])


def direct_four():
    shape=(2,2,2)
    labels,G=generators(shape)
    pts=list(grid((4,4,4)))
    pos={x:i for i,x in enumerate(pts)}
    columns=[sum(((G[x]>>j)&1)<<i for i,x in enumerate(pts)) for j in range(len(labels))]
    step=[]
    for stride in (16,4,1):
        low=sum(1<<i for i in range(64) if i//stride%4==0)
        step.append((stride,low))
    rows=[]
    for active in masks(shape):
        t,neg=base(shape,active)
        state=sum(t[x]<<i for i,x in enumerate(pts))
        hist=Counter()
        for i in range(1<<len(labels)):
            if i:
                state^=columns[(i&-i).bit_length()-1]
            broken=sum((state^(((state&~low)>>stride)|((state&low)<<(3*stride)))).bit_count()
                       for stride,low in step)
            energy=192-2*broken
            assert energy%4==0
            hist[energy//4]+=1
        Z=sum(Q(2)**e*v for e,v in hist.items())
        slopes=[G[2*x,2*y,2*z]^G[2*x+1,2*y,2*z] for x,y,z in sorted(active)]
        assert 2**len(labels)*transfer(slopes,neg)==Z
        rows.append(dict(active=sorted(active),nullity=nullity(shape,active),
                         energy_over_four=dict(sorted(hist.items())),Z=str(Z)))
    return rows


if __name__=='__main__':
    out=dict(rank=[check_rank(shape) for shape in ((2,2,2),(2,3,2),(3,3,3),(4,3,5),
                                                  (5,3,4),(6,4,6),(7,6,8))],
             families=[check_active(shape) for shape in ((2,2,2),(2,3,3),(3,3,2),(4,3,2))],
             K='log(2)/4',periodic_four=direct_four())
    print(out['periodic_four'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')

