"""Third Laurent slot at q=-1, with exact inserted Haar integrals on U(3)."""
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import sympy as sp

from PairPlane136 import trace_moment
from Reciprocal135 import common_denominator,q
from PortMod135Recover import lift_mod_p

root=Path(__file__).resolve().parent
a,b,c=sp.symbols("a b c",nonzero=True)
j=sp.Symbol("j")
z=sp.Symbol("z")
angles=(a,b,c)
v=[t+1/t for t in angles]
x=[a*b*c+1/(a*b*c),*v]
X=sum(x)
Xv=sum(v)
U2=sum(i**2 for i in x)
U3=sum(i**3 for i in x)
J1=X+2*Xv
J2=6-U2/2-(sum(i**2 for i in v)+Xv**2)/4
B2=8-U2/2
B3=-X+U3/6


@cache
def weights(F,s):
    """Normalized Weyl constant term for F X^(2j-s), Fredholm factors unexpanded."""
    # F and X are symmetric in a,b,c; fix one of the two alternants.
    norm=(a-b)*(a-c)*(b-c)/(a**2*b)
    coeff=Counter()
    for monomial,m in sp.expand(F*norm).as_coefficients_dict().items():
        exp=monomial.as_powers_dict()
        A,B,C=(int(exp[t]) for t in angles)
        offsets=[-s-A-B+C,-s+A-B-C,-s-A+B-C]
        if any(i%2 for i in offsets):
            continue
        ids=tuple(sorted(min(d//2,-s-d//2) for d in offsets))
        coeff[ids]+=m
    return dict(coeff)


def binom0(n,k):
    return comb(n,k) if n>=0 and 0<=k<=n else 0


def moment(F,s,J):
    ws=weights(F,s)
    n=2*J-s
    if n<0:
        return sp.Integer(0)
    return sum(m*sp.prod(binom0(n,J+t) for t in offs) for offs,m in ws.items())


@cache
def fac_ratio(t):
    """j!/(j+t)! as a rational function of j."""
    return (sp.Integer(1)/sp.prod(j+i for i in range(1,t+1)) if t>=0
            else sp.prod(j-i for i in range(-t)))


@cache
def moment_rational(F,s):
    ws=weights(F,s)
    denom=sp.prod(2*j-i for i in range(s))**3
    terms=[m*sp.prod(fac_ratio(t)*fac_ratio(-s-t) for t in offsets) for offsets,m in ws.items() if m]
    return sp.factor(sp.together(sum(terms)/denom))


def constants(J):
    h=2*J
    def A(F,s):
        return moment(F,s,J)/sp.Integer(4)**(h-s+1)
    def B(F,s):
        return (h-s+1)*moment(F,s,J)/sp.Integer(4)**(h-s+2)
    lead=A(sp.Integer(1),0)/2
    next_slot=(-2*A(1,0)+A(J1,1)+A(J2,2)-sp.Rational(4,3)*B(1,0)
               -B(B2,2)-B(B3,3))/2
    return lead,next_slot


def rational_feedback():
    # Divide out binom(2j,j)^3 /(2*4^(2j+1)).
    def A(F,s):
        return 4**s*moment_rational(F,s)
    def B(F,s):
        return sp.Rational(4)**(s-1)*(2*j-s+1)*moment_rational(F,s)
    lead=sp.factor(A(1,0))
    corr=sp.factor(-2*A(1,0)+A(J1,1)+A(J2,2)-sp.Rational(4,3)*B(1,0)-B(B2,2)-B(B3,3))
    return lead,sp.factor(corr/lead)


def cayley(row,p=None):
    """Top and third coefficients under q=(d-1)/(d+1), via exact polynomial shifts."""
    from math import comb
    num,den=row["numerator"],row["denominator"]
    deg=max(len(num),len(den))-1
    def shift(poly):
        return [sum(v*sum((-1)**(i-k)*binom0(i,k)*binom0(deg-i,m-k)
                          for k in range(max(0,m-(deg-i)),min(m,i)+1)) for i,v in enumerate(poly))
                for m in range(deg+1)]
    n,d=shift(num),shift(den)
    if p:
        n,d=([x%p for x in poly] for poly in (n,d))
    order=next(i for i,v in enumerate(d) if v)
    i0=next(i for i,v in enumerate(n) if v)
    n=n[i0:]; d=d[order:]
    div=(lambda x: x*pow(d[0],-1,p)%p) if p else (lambda x:Fraction(x,d[0]))
    a0=div(n[0])
    n+= [0,0]; d+=[0,0]
    a1=div(n[1]-d[1]*a0)
    assert a1==0
    return order-i0,a0,div(n[2]-d[2]*a0)


def modular_row(k):
    record=json.loads((root/f"PairPlane136-mod1{k}.json").read_text())
    p=record["points"][0][0]
    points=[(xx,v) for (_,xx),v in zip(record["points"],record["values"])]
    D=common_denominator(k+1)
    half=lift_mod_p(points,D,p)
    full=[half[min(i,D.degree()-i)] for i in range(D.degree()+1)]
    row=dict(numerator=full,denominator=[int(14*v) for v in reversed(D.all_coeffs())])
    return p,cayley(row,p)


if __name__=="__main__":
    numerator,ratio=rational_feedback()
    print("M / central binomial cubed",numerator)
    print("third / leading in c",ratio)
    assert sp.cancel(numerator-4*(2*j+1)**2/((j+1)**3*(j+2)**2))==0
    rows=[r for r in json.loads((root/"CyclotomicJet134-order6.json").read_text())["rows"] if r["j"]==1]
    rows.extend(json.loads((root/f"Reciprocal135_R1{k}.json").read_text()) for k in (6,7))
    for J in range(1,13):
        L,N=constants(J)
        assert trace_moment(1,3,2*J)==moment(1,0,J)
        assert sp.cancel(ratio.subs(j,J)*L-N)==0
        if J<=5:
            row=next(r for r in rows if r["k"]==J+2)
            assert cayley(row)==(2*J+1,L,N),(row["k"],cayley(row),(2*J+1,L,N))
        elif J<=7:
            p,actual=modular_row(J+2)
            mod=lambda r:int(r.p)*pow(int(r.q),-1,p)%p
            assert actual==(2*J+1,mod(L),mod(N))
        print("k,j,leading,third",J+2,J,L,N)
