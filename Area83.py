"""True tilted transverse tori. Bounds use positive integer matrices and rational ratios."""
from fractions import Fraction as F

import numpy as np


def patch(L):
    return [[i,L*(i//L)+(i+1)%L,(i+L)%(L*L)] for i in range(L*L)]


def graph_matrix(L,a=5,b=23):
    n=L*L
    rows=patch(L)
    even=[s for s in range(1<<n) if s.bit_count()%2==0]
    full=[]
    for s in range(1<<n):
        v=[1]
        for sites in rows:
            k=sum(s>>i&1 for i in sites)
            x=(b+a)**(3-k)*(b-a)**k
            y=(b-a)**(3-k)*(b+a)**k
            v=[w*((x+y)//2) for w in v]+[w*((x-y)//2) for w in v]
        full.append([v[j] for j in even])
    z=np.array(full,dtype=object)
    for j in range(n):
        k=1<<j
        for i in range(0,len(z),2*k):
            x=z[i:i+k].copy()
            y=z[i+k:i+2*k].copy()
            z[i:i+k],z[i+k:i+2*k]=x+y,x-y
    return even,z[even,:]//(1<<n)


def bounds(M,steps=32):
    v=np.ones(len(M),dtype=object)
    for _ in range(steps):v=M@v
    w=M@v
    ratios=[F(a,b) for a,b in zip(w,v)]
    return min(ratios),max(ratios)


def check_plaquettes(L):
    rows=patch(L)
    # Each site is one child of three lower sites. A pair of adjacent middle
    # sites has a common predecessor and a common successor.
    n=L*L
    tree=[(s,s-1 if s%L else s-L) for s in range(1,n)]
    for v,w in tree:
        assert set(rows[v])&set(rows[w])
        assert any(v in p and w in p for p in rows)
    if n<=9:
        images={0}
        for v,w in tree:
            images|={s^(1<<v)^(1<<w) for s in images}
        assert len(images)==2**(n-1) and all(s.bit_count()%2==0 for s in images)


if __name__=="__main__":
    for l in (2,3):
        check_plaquettes(l)
        even,m=graph_matrix(l)
        keep=[i for i,s in enumerate(even) if 3*s.bit_count()<l*l]
        lo,hi=bounds(m)
        a,b=bounds(m[np.ix_(keep,keep)])
        err=(1-b/lo,1-a/hi)
        print(l,len(keep),len(even),"relative Perron loss in",tuple(map(float,err)))
        assert 0<err[0]<=err[1]<1
        if l==3:
            assert F(2120158,10**8)<err[0] and err[1]<F(2120159,10**8)
        _,ordered=graph_matrix(l,1,1)
        assert np.all(ordered==1<<(l*l+1))
