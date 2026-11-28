"""Distance-transform of the actual spins, including spectral weights and short distances."""
from fractions import Fraction as F
from math import comb
from sympy import Poly, symmetrize, symbols
from Cuts88 import plane_series
from Harmonic87 import spectrum
from Angular89 import coefficients
from BandTrace89 import coords,s,b


def physical_rows(order):
    x,y=symbols('x y')
    rows=[]
    for d in range(4):
        row=[]
        for p in spectrum(d,order,plane_series):
            q,r,sub=symmetrize(p.as_expr(),[x,y],formal=True)
            assert r==0
            row.append(Poly(q.subs({sub[0][0]:s,sub[1][0]:b}),s,b))
        rows.append(row)
    return rows


def avg(p):
    return sum(int(c)*coefficients(j,m//2+1)[-1]
               for (m,j),c in p.terms() if m%2==0)


def weight(row,n,u,power):
    return sum((row[n-j]*((-u)**j*comb(power+j-1,j)) for j in range(n+1)),Poly(0,s,b))


if __name__=='__main__':
    import numpy as np
    from mpmath import mp
    from sympy import lambdify
    from BandTrace89 import band
    u=5
    rows=physical_rows(7)
    weights=[weight(rows[3],n,u,3) for n in range(8)]
    mp.dps=60
    J=lambda v:2*mp.ellipk(16/v**2)/(mp.pi*v)
    basis=[1,J(mp.mpf(u)),mp.diff(J,u)]
    axis=2*np.cos(2*np.pi*np.arange(128)/128)
    S=axis[:,None]+axis[None,:]
    B=axis[:,None]*axis[None,:]
    resolvent=[]
    for n in range(8):
        prefix=sum((weight(rows[d],n-1,u,d+1) for d in range(3)),Poly(0,s,b))
        v=coords(n,u,weights)
        v[0]+=avg(prefix)
        sample=lambdify((s,b),weights[n].as_expr(),'numpy')(S,B)
        for j in range(1,n+1):
            sample+=lambdify((s,b),band[j],'numpy')(S,B)*resolvent[n-j]
        resolvent.append(sample/(u-S))
        measured=np.mean(resolvent[n]+lambdify((s,b),prefix.as_expr(),'numpy')(S,B))
        exact=sum(mp.mpf(q.numerator)/q.denominator*e for q,e in zip(v,basis))
        assert abs(measured-float(exact))<1e-11*max(1,abs(measured))
        if n==0: assert v==[0,1,0]
        if n==1: assert v==[0,-5,-21]
        print(n,*(str(q) for q in v),mp.nstr(exact,12))
