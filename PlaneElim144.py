"""Exact rational checks of ferromagnetic plane elimination and monotone window bounds."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod,log
from pathlib import Path
import json

A,B=3,2   # integer Boltzmann weights of an equal and an unequal spin pair


def rectangular_edges(xs):
    return [(i,j) for j,p in enumerate(xs) for i in range(j)
            if sum(abs(a-b) for a,b in zip(p,xs[i]))==1]


def box_test(nx,nz,two_caps):
    points=[(x,z) for x in range(nx) for z in range(nz)]
    sites=len(points)
    edges=rectangular_edges(points)
    masks=list(product((0,1),repeat=sites))
    plane={m:prod(A if m[i]==m[j] else B for i,j in edges) for m in masks}
    zbase=sum(plane.values())
    k=2 if two_caps else 1
    def val(spin,plus):
        aligned=plus if spin else k-plus
        return A**aligned*B**(k-aligned)
    @cache
    def increment(i,r,bc,prefix):
        ids=[j for j,p in enumerate(points) if max(abs(a-b) for a,b in zip(p,points[i]))<=r]
        remap={j:k for k,j in enumerate(ids)}
        inside=[(remap[p],remap[q]) for p,q in edges if p in remap and q in remap]
        cut=[remap[p if p in remap else q] for p,q in edges if (p in remap)!=(q in remap)]
        old=new=0
        for s in product((0,1),repeat=len(ids)):
            w=prod(A if s[p]==s[q] else B for p,q in inside)
            if bc!=2:
                w*=prod(A if s[q]==bc else B for q in cut)
            w*=prod(val(s[remap[j]],n) for j,n in enumerate(prefix[:-1]) if j in remap)
            old+=w
            new+=w*val(s[remap[i]],prefix[-1])
        return F(new,old)
    totals=[[F(0) for _ in range(3)] for _ in range(max(nx,nz))]
    actual=0
    @cache
    def conditioned(field):
        z=sum(w*prod(val(x,y) for x,y in zip(s,field)) for s,w in plane.items())
        prevlo=0
        prevhi=None
        rows=[]
        for r in range(len(totals)):
            lo=mid=hi=F(zbase)
            for i,n in enumerate(field):
                h=field[:i+1]
                pos=int(2*n>=k)
                lo*=increment(i,r,1-pos,h)
                mid*=increment(i,r,2,h)
                hi*=increment(i,r,pos,h)
            assert prevlo<=lo<=mid<=hi and lo<=z<=hi
            assert prevhi is None or hi<=prevhi
            prevlo,prevhi=lo,hi
            rows.append((lo,mid,hi))
        assert list(rows[-1])==[z,z,z]
        return z,rows
    for caps in product(masks,repeat=k):
        field=tuple(map(sum,zip(*caps)))
        z,rows=conditioned(field)
        w=prod(plane[x] for x in caps)
        actual+=w*z
        for dst,src in zip(totals,rows):
            for i in range(3): dst[i]+=w*src[i]
    # Independent contraction along the third coordinate, using no eliminated plane.
    slice_pts=[(a,y) for a in range(nx) for y in range(k+1)]
    slice_edges=rectangular_edges(slice_pts)
    slice_rows=list(product((0,1),repeat=len(slice_pts)))
    local=[prod(A if s[a]==s[b] else B for a,b in slice_edges) for s in slice_rows]
    weights=local[:]
    for _ in range(1,nz):
        weights=[f*sum(g*prod(A if x==y else B for x,y in zip(s,v))
                    for g,s in zip(weights,slice_rows)) for f,v in zip(local,slice_rows)]
    assert sum(weights)==actual
    return dict(n=[nx,k+1,nz],conditioned_fields=conditioned.cache_info().currsize,
                partition_integer=str(actual),windows=[dict(radius=j,
                    width_per_site=log(float(h/l))/(sites*(k+1)),
                    free_error_per_site=log(float(m/actual))/(sites*(k+1)))
                    for j,(l,m,h) in enumerate(totals)])


if __name__=='__main__':
    data=[box_test(2,2,True),box_test(2,3,False),box_test(2,3,True)]
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')
    print(data)
