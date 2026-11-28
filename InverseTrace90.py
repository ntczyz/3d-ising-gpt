"""Reconstruct the true scaled axial transform directly from bulk inverse correlations."""
from contextlib import redirect_stdout
from io import StringIO
from math import comb
from sympy import Poly, symbols, symmetrize
from Cuts88 import plane_series
from Inverse88 import kernel
from BandTrace89 import coords,s,b


def choose(n,k):
    if n<0:
        return (-1)**k*comb(k-1-n,k)
    return comb(n,k) if k<=n else 0


def physical(order,u=5):
    x,y=symbols('x y')
    with redirect_stdout(StringIO()):
        h=kernel(max(3,3*(order+1)//2))
    f=[Poly(0,x,y) for _ in range(order+1)]
    def phases(v):
        ps=[Poly(2,x,y),Poly(v,x,y)]
        for _ in range(2,len(h)):
            ps.append(v*ps[-1]-ps[-2])
        ps[0]=Poly(1,x,y)
        return ps
    px,py=phases(x),phases(y)
    for n,row in enumerate(h):
        for (d,i,j),c in row.items():
            if i<0 or j<0: continue
            p=c*px[i]*py[j]
            start=n-d-1
            for k in range(max(0,-start),order-start+1):
                f[start+k]+=p*(u**k*choose(1-d,k))
    terms=[]
    for p in f:
        q,r,sub=symmetrize(p.as_expr(),[x,y],formal=True)
        assert r==0
        terms.append(-q.subs({sub[0][0]:s,sub[1][0]:b}))
    assert terms[0]==s-u
    neg=[0]*(order+1)
    for d in range(1,(order-1)//2+1):
        g=plane_series(d,order-2*d-1,[(0,0)])[0,0]
        for k,c in enumerate(g):
            start=2*d+1+k
            for j in range(order-start+1):
                neg[start+j]+=c*u**j*choose(d-1,j)
    out=[]
    for n in range(order+1):
        v=coords(n,u,terms=terms)
        v[0]-=neg[n]
        out.append(v)
    return out


if __name__=='__main__':
    from SpinTrace89 import physical_rows,weight,avg
    rows=physical_rows(7)
    weights=[weight(rows[3],n,5,3) for n in range(8)]
    for n,v in enumerate(physical(8)):
        if n<8:
            ref=coords(n,5,weights)
            ref[0]+=sum(avg(weight(rows[d],n-1,5,d+1)) for d in range(3))
            assert v==ref,(n,v,ref)
        print(n,*(str(q) for q in v),flush=True)
