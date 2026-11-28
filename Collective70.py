"""Collective Krylov bounds using physical slab partition functions, exact arithmetic."""
from fractions import Fraction as F
from math import comb, isqrt
import numpy as np


def plane(rows,cols,a=1,b=2):
    n=rows*cols
    edges=[(i,i+1) for i in range(n) if i%cols+1<cols]+[(i,i+cols) for i in range(n-cols)]
    cuts=[sum(((s>>i)^(s>>j))&1 for i,j in edges) for s in range(1<<n)]
    return [a**k*b**(len(edges)-k) for k in cuts]


def moments(ws,order,a=1,b=2):
    n=(len(ws)-1).bit_length()
    z=sum(ws)
    # At u=1/3 each longitudinal factor is 4/3 or 2/3.
    step=z*(a+b)**n
    same,flip=2*b,2*a
    v=ws[:]
    out=[F(1),F(1)]
    for k in range(2,order+1):
        for i in range(n):
            h=1<<i
            for j in range(len(ws)):
                if not j&h:
                    x,y=v[j],v[j+h]
                    v[j],v[j+h]=same*x+flip*y,flip*x+same*y
        v=[x*y for x,y in zip(v,ws)]
        out.append(F(sum(v),z*step**(k-1)))
    cos=[same**(n-j)*flip**j+same**j*flip**(n-j) for j in range(n+1)]
    tr2=F(sum(x*y*cos[(s^t).bit_count()]**2 for s,x in enumerate(ws) for t,y in enumerate(ws)),
          4*step**2)
    return out,tr2


def sqrt_upper(q,digits=14):
    scale=10**digits
    return F(isqrt(q.numerator*scale**2//q.denominator)+1,scale)


def bound(mu,tr2,m):
    # Orthogonalize monic polynomials against the exact vacuum moments.
    def dot(a,b,shift=0):
        return sum(x*y*mu[i+j+shift] for i,x in enumerate(a) for j,y in enumerate(b))
    basis=[]
    norms=[]
    for k in range(m+1):
        p=[F(0)]*k+[F(1)]
        for r,g in zip(basis,norms):
            coeff=dot(p,r)/g
            for j,x in enumerate(r):
                p[j]-=coeff*x
        norm=dot(p,p)
        assert norm>0
        norms.append(norm)
        basis.append(p)
    scales=np.sqrt([float(g) for g in norms])
    H=np.array([[float(dot(p,r,1))/(x*y) for r,y in zip(basis,scales)]
                for p,x in zip(basis,scales)])
    vals,vecs=np.linalg.eigh(H)
    v=vecs[:,-1]/scales
    w=[int(round(a/max(abs(v))*10**16)) for a in v]
    p=[sum(w[k]*basis[k][j] for k in range(j,m+1)) for j in range(m+1)]
    scale=max(map(abs,p))
    p=[round(x*10**15/scale) for x in p]
    norm=dot(p,p)
    theta=dot(p,p,1)/norm
    var=dot(p,p,2)/norm-theta**2
    b=sqrt_upper(tr2-2*mu[3]+mu[2]**2)
    assert var>=0
    hi=theta+var/(theta-b) if theta>b else None
    return theta,hi,b,p


def pair_gap(ws,m):
    n=(len(ws)-1).bit_length()
    z=sum(ws)
    pairs=[p for p in range(len(ws)) if p.bit_count()==2]
    c={a:F(sum((-1)**((s&a).bit_count())*w for s,w in enumerate(ws)),z)
       for a in {p^q for p in pairs for q in pairs}|set(pairs)}
    v=[c[p] for p in pairs]
    orth=[]
    for k in range(m+1):
        w=v[:]
        for r,g in orth:
            a=sum(x*y for x,y in zip(w,r))/g
            w=[x-a*y for x,y in zip(w,r)]
        g=sum(x*x for x in w)
        if k==m or not g:
            return g
        orth.append((w,g))
        v=[sum((c[p^q]-c[p]*c[q])*x for q,x in zip(pairs,v)) for p in pairs]


def infinite_plane_factors(mmax):
    # Compare moments of 2*adjacency at zero with the punctured relative lattice.
    mu=[0 if k%2 else 2**k*comb(k,k//2)**2 for k in range(2*mmax+3)]
    def orth(vecs, scalar):
        ob=[]
        for v in vecs:
            v=dict(v)
            for r,g in ob:
                a=F(scalar(v,r),g)
                for j,x in r.items():
                    v[j]=v.get(j,0)-a*x
            ob.append((v,scalar(v,v)))
        return [g for _,g in ob]
    h=orth([{i:1} for i in range(mmax+2)],
           lambda p,q:sum(x*y*mu[i+j] for i,x in p.items() for j,y in q.items()))
    steps=((1,0),(-1,0),(0,1),(0,-1))
    vs=[dict.fromkeys(steps,1)]
    for _ in range(mmax):
        out={}
        for (i,j),v in vs[-1].items():
            for a,b in steps:
                ij=(i+a,j+b)
                if ij!=(0,0):
                    out[ij]=out.get(ij,0)+2*v
        vs.append(out)
    weights=orth(vs,lambda p,q:sum(x*q.get(i,0) for i,x in p.items()))
    assert all(F(a,2)==F(b,8) for a,b in zip(weights,h[1:]))
    return [F(g,2) for g in weights]


def check_gap():
    import mpmath as mp
    ws=plane(2,3)
    z=sum(ws)
    even=[a for a in range(len(ws)) if a.bit_count()%2==0]
    with mp.workdps(55):
        c={a:mp.mpf(sum((-1)**((s&a).bit_count())*w for s,w in enumerate(ws)))/z for a in even}
        u=mp.mpf(1)/100
        T=mp.matrix([[u**((a.bit_count()+b.bit_count())//2)*c[a^b] for b in even] for a in even])
        lam=mp.eigsy(T,eigvals_only=True)[len(even)-1]
        v=mp.eye(len(even))[:,0]
        basis=[v]
        for m in (1,2):
            v=T*v
            for w in basis:
                v-=mp.fdot(w,v)*w
            v/=mp.norm(v)
            basis.append(v)
            h=mp.matrix([[mp.fdot(a,T*b) for a in basis] for b in basis])
            scaled=(lam-mp.eigsy(h,eigvals_only=True)[m])/u**(4*m+2)
            expected=float(pair_gap(ws,m))
            assert abs(float(scaled)-expected)<.001


if __name__=='__main__':
    check_gap()
    print('large-period leading factors',infinite_plane_factors(6))
    for dims in ((2,3),(2,4),(3,3)):
        ws=plane(*dims)
        mu,tr2=moments(ws,12)
        for m in (1,2,3,4):
            l,h,b,p=bound(mu,tr2,m)
            print(dims,m+1,(l*10**12).__floor__(), (h*10**12).__ceil__() if h else None,
                  'gap factor',float(pair_gap(ws,m)), 'tail bound',float(b))
            if m==4:
                print('polynomial witness',p)
    mu,tr2=moments(plane(3,3,9,14),12,9,14)
    l,h,_,_=bound(mu,tr2,4)
    assert F(103944974008368,10**14)<l<=h<F(103944974008370,10**14)
