"""Integrate the actual one-source dispersion jets at auxiliary mass u=5.

Output coordinates in the basis (1,J(5),J'(5)), J(u)=<1/(u-s)>.
The coefficient of t^n uses the known band through t^(n+1).
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from sympy import Poly, symbols
from Angular89 import coefficients

s,b=symbols('s b')
band=[s,s**2-4,s**3-7*s,s**4-9*s**2-4,s**5-10*s**3-7*s,
      s**6-10*s**4-18*s**2-44,s**7-9*s**5-44*s**3+17*s,
      s**8-7*s**6-90*s**4+178*s**2-628+24*b]


def coords(n,u=5,weight=None,terms=None):
    # Jet of the two solutions of (v³-16v)J''+(3v²-16)J'+vJ=0.
    def fundamental(x,y):
        jet=[F(x),F(y)]
        for k in range(n+1):
            prev=jet[k-1] if k else 0
            value=((3*u*u-16)*(k+1)**2*jet[k+1]
                   +u*(3*k*k+3*k+1)*jet[k]+k*k*prev)
            jet.append(-value/((u**3-16*u)*(k+2)*(k+1)))
        return jet
    def power(m,j):
        return comb(m,j)*u**(m-j) if 0<=j<=m else 0
    jets=[]
    for x,y in [(1,0),(0,1)]:
        base=fundamental(x,y)
        # <b/(v-s)> = 4J + (v²-16)(J+vJ')/2.
        tagged=[]
        for i in range(n+1):
            val=4*base[i]
            for l in range(min(i,2)+1):
                k=i-l
                val+=F(power(2,l)-16*(l==0),2)*(k+1)*(base[k]+u*base[k+1])
            tagged.append(val)
        jets.append([base,tagged])
    @lru_cache(None)
    def rational_moment(m,j,h):
        # Coefficient in (v-u)^h of <s^m b^j/(v-s)>.
        avg=coefficients(j,m//2+1)
        const=-sum(power(m-1-k,h)*avg[k//2] for k in range(0,m,2))
        values=[sum(power(m,l)*pair[j][h-l] for l in range(min(m,h)+1))
                for pair in jets]
        return [(-1)**h*v for v in [const,*values]]
    totals=[F(0)]*3
    if terms is None:
        terms=band
    if weight is None:
        weight=[Poly(1,s,b)]+[Poly(0,s,b)]*n
    products=[Poly(1,s,b)]+[Poly(0,s,b)]*n
    for h in range(n+1):
        numerator=sum((weight[n-k]*products[k] for k in range(n+1)),Poly(0,s,b))
        for (m,j),c in numerator.terms():
            if c:
                vals=rational_moment(m,j,h)
                for i in range(3): totals[i]+=F(c)*vals[i]
        products=[sum((products[k-j]*Poly(terms[j],s,b) for j in range(1,k+1)),
                       Poly(0,s,b)) for k in range(n+1)]
    return totals


if __name__=='__main__':
    from mpmath import mp
    import numpy as np
    mp.dps=65
    u=5
    J=lambda v:2*mp.ellipk(16/v**2)/(mp.pi*v)
    basis=[1,J(mp.mpf(u)),mp.diff(J,u)]
    axis=2*np.cos(2*np.pi*np.arange(128)/128)
    S=axis[:,None]+axis[None,:]
    B=axis[:,None]*axis[None,:]
    from sympy import lambdify
    vals=[lambdify((s,b),v,'numpy')(S,B) for v in band]
    direct=[1/(u-S)]
    for n in range(8):
        if n: direct.append(sum(vals[j]*direct[n-j] for j in range(1,n+1))/(u-S))
        a=coords(n)
        exact=sum(mp.mpf(v.numerator)/v.denominator*x for v,x in zip(a,basis))
        assert abs(float(exact)-direct[n].mean()) < 1e-12*max(1,abs(float(exact)))
        print(n,*(str(v) for v in a),mp.nstr(exact,10))
