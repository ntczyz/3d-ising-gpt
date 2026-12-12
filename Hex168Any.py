"""Exact all-energy column for a freely specified physical representative.
Index p in the six-cycle has axis p%3. Even p fixes A, odd p fixes B.
Each plane is grouped by both of its projections onto adjacent weighted slices.
"""
from collections import Counter
from itertools import product
from math import prod
from random import Random
from pathlib import Path
import json
from Hex168 import verify_kernel, direct, grid, mm, contraction

def fields(n,off):
    def entry(p,i,j,k):
        axis=p%3
        point=[0,0,0]
        point[axis]=(i+(p%2))%n[axis]
        point[(axis+2)%3]=j
        point[(axis+1)%3]=k
        def sign(x):
            return -1 if tuple((2*a+(-1 if p%2 else 1)*v)%(2*b) for a,b,v in zip(point,n,x)) in off else 1
        return sum(sign(x)*sign(tuple(1-v if t==axis else v for t,v in enumerate(x)))
                   for x in grid((2,2,2)) if x[axis]==0)
    return [tuple(tuple(tuple(entry(p,i,j,k) for k in range(n[(p+1)%3]))
                 for j in range(n[(p+2)%3])) for i in range(n[p%3])) for p in range(6)]

def diff(a):
    return tuple(tuple(x*y for x,y in zip(v,w)) for v,w in zip(a,a[1:]+a[:1]))

def act(w,v):
    return tuple(tuple(sum(y*z for y,z in zip(row,x)) for row in plane)
                 for plane,x in zip(w,v))

def trans(w):
    return tuple(tuple(zip(*plane)) for plane in w)

def pair(u,wv,s):
    return sum((-1 if s and i==len(u)-1 else 1)*sum(a*b for a,b in zip(x,y)) for i,(x,y) in enumerate(zip(u,wv)))

def profiles(w1,w2):
    n,m=len(w1),len(w2)
    rows=list(product((1,-1),repeat=m))
    t=Counter()
    L={}
    R={}
    for f in product(rows,repeat=n):
        a=diff(f)
        b=diff(list(zip(*f)))
        l,r=act(w1,a),act(trans(w2),b)
        L[l]=a
        R[r]=b
        t[l,r]+=1
    return list(L),R,t

def compute(n,off):
    v=prod(n)
    d=verify_kernel(n)
    w=fields(n,off)
    objects=[profiles(w[i],w[(i+1)%6]) for i in range(6)]
    dims=[]
    # Use exact Kronecker packing. For small boxes y records broken edges.
    bits=d+2*sum(n)
    parts=[]
    for i,(L,R,t) in enumerate(objects):
        dims.append([len(L),len(R),len(t)])
        nxt=objects[(i+1)%6][0]
        matrix=[[t[l,r] for r in R] for l in L]
        pairset=[]
        for seam in (False,True):
            step=[[1 << (bits*((4*v-pair(R[r],l,seam))//2)) for l in nxt] for r in R]
            pairset.append(mm(matrix,step))
        parts.append(pairset)
    packed=0
    for a,b,c in grid((2,2,2)):
        X,Y,Z,U,V,W=[M[s] for M,s in zip(parts,(a,b,c,a,b,c))]
        P=mm(mm(X,Y),Z)
        Q=mm(mm(U,V),W)
        packed+=sum(x*y for r,s in zip(P,zip(*Q)) for x,y in zip(r,s))
    den=1<<(2*sum(n)-1)
    z={}
    for e in range(24*v+1):
        num=packed% (1<<bits)
        packed>>=bits
        assert num%den==0
        if num:z[e]=num//den
    assert not packed and sum(z.values())==1<<d
    assert all(z.get(24*v-k)==c for k,c in z.items())
    if d<=22:assert z==direct(n,off)
    return dict(half=n,offset=sorted(off),direct_checked=d<=22,dimensions=dims,histogram=z)

if __name__=='__main__':
    data=[]
    rng=Random(168)
    for n in [(1,2,3),(2,2,2),(2,2,3),(3,3,3)]:
        pts=list(grid(tuple(2*k for k in n)))
        for off in [set(),{pts[0]},set(x for x in pts if max(x)<=1),set(x for x in pts if rng.randrange(2))]:
            if n==(3,3,3) and len(off)>8:continue
            z=compute(n,off)
            if not off:assert z['histogram']==contraction(n)['histogram']
            data.append(z)
            print(n,len(off),len(z['histogram']),z['dimensions'],flush=True)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=1)+'\n')

