"""Exact conditional scatter moments, equitable quotients and Perron enclosures."""
from collections import Counter
from fractions import Fraction as F
from math import gcd
from itertools import combinations,permutations

import numpy as np
from Area83 import patch,graph_matrix,bounds


def signatures(L,A,t=F(5,23)):
    rows=[sum(1<<i for i in sites) for sites in patch(L)]
    return stats(rows,A,t)


def stats(rows,A,t):
    n=len(rows)
    u=(1-t*t)/(1+3*t*t)
    v=(1-t*t)/(3+t*t)
    k=[(a&A).bit_count() for a in rows]
    hist=tuple(k.count(i) for i in range(4))
    one=[u**(3-i)*v**i for i in range(4)]
    mean=(n-sum(h*p for h,p in zip(hist,one)))/2
    var=sum(h*(1-p*p) for h,p in zip(hist,one))
    for i,j in combinations(range(n),2):
        p=rows[i]&rows[j]
        if not p:continue
        assert p.bit_count()==1
        odd=bool(p&A)
        r=v if odd else u
        pair=(-1 if odd else 1)*r
        var+=2*(pair-r*r)*one[k[i]]*one[k[j]]/(r*r)
    return hist,mean,var/4


def enclose(T,groups):
    # Restrict to vectors constant on each class. Iterate the averaged matrix
    # to obtain a positive trial; then check all physical rows exactly.
    keys=list(dict.fromkeys(groups))
    ix=[[i for i,g in enumerate(groups) if g==k] for k in keys]
    sums=np.stack([T[:,i].sum(axis=1) for i in ix],axis=1)
    from math import lcm
    div=lcm(*map(len,ix))
    M=np.stack([sums[i].sum(axis=0)*(div//len(i)) for i in ix])
    v=np.ones(len(ix),dtype=object)
    for _ in range(40):
        v=M@v
        v=v//gcd(*v)
    r=sums@v
    ratios=[F(r[i],v[keys.index(g)]) for i,g in enumerate(groups)]
    exact=all(all(list(sums[i[0]])==list(sums[j]) for j in i) for i in ix)
    return len(ix), exact, float(max(ratios)/min(ratios)-1)


if __name__=="__main__":
    t=F(5,23)
    e,T=graph_matrix(3)
    stats3=[signatures(3,a) for a in e]
    for i,(h,m,v) in enumerate(stats3):
        S=sum(T[i])
        assert m==F(sum(w*b.bit_count() for w,b in zip(T[i],e)),S)
        assert v==F(sum(w*b.bit_count()**2 for w,b in zip(T[i],e)),S)-m*m
    for groups in ([a.bit_count() for a in e],[s[0] for s in stats3],
                   [(s[0],s[2]) for s in stats3]):
        print("classes, equitable, enclosure relative width",enclose(T,groups))
    groups=[a.bit_count() for a in e]
    for expected in (12,14):
        keys=list(dict.fromkeys(groups))
        ix=[[i for i,g in enumerate(groups) if g==k] for k in keys]
        sums=np.stack([T[:,i].sum(axis=1) for i in ix],axis=1)
        groups=[(g,tuple(r)) for g,r in zip(groups,sums)]
        assert len(set(groups))==expected
    def orbit(s):
        pts=[(i//3,i%3,-(i//3+i%3)) for i in range(9) if s>>i&1]
        return min(sum(1<<(3*((p[j]+r)%3)+(p[k]+c)%3) for p in pts)
                   for j,k,_ in permutations(range(3)) for r in range(3) for c in range(3))
    assert len(set(zip(groups,map(orbit,e))))==14
    print("symmetry quotient",enclose(T,groups))
    for L in (3,5):
        prev={}
        for comb in combinations(range(L*L),2):
            a=sum(1<<i for i in comb);h,m,v=signatures(L,a)
            if h in prev and prev[h][1]!=v:
                print("same histogram, different variance",L,prev[h][0],comb,h,v-prev[h][1]);break
            prev[h]=(comb,v)

    # Three-slice identity checked from the true two-interface transfer.
    for l in (2,3):
        n=l*l
        even,T=graph_matrix(l)
        T=T*F(1,23**(3*n))
        spins=range(1<<n)
        plus=[sum(1<<i for i in tri) for tri in patch(l)]
        minus=[sum(1<<j for j,r in enumerate(plus) if r>>i&1) for i in range(n)]
        def weight(s,tri):
            return (1+3*t*t) if (s&tri) in (0,tri) else (1-t*t)
        z=F()
        for s in spins:
            from math import prod
            v=prod(weight(s,r) for r in plus)
            assert v==prod(weight(s,r) for r in minus)
            z+=v*v
        assert (T[0,:]@T[:,0])==z/(1<<n)
