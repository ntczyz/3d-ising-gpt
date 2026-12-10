"""Exact low-memory integer evaluations of the longitudinal jet and full R_16 reconstruction."""
from fractions import Fraction
from functools import cache
from math import lcm
from pathlib import Path
import json
import sympy as sp

from Reciprocal135 import common_denominator, first_terms, polynomial, q

root=Path(__file__).resolve().parent


@cache
def geometry(L,M,A,B):
    edges=[]
    for j in range(M):
        for i in range(L):
            site=i+L*j
            if i+1<L:
                edges.append((1,0,(1<<site)^(1<<(site+1))))
            if j+1<M:
                edges.append((0,1,(1<<site)^(1<<(site+L))))
    reachable={(0,0):{0}}
    for n in range(1,A+B+1):
        for a in range(max(0,n-B),min(A,n)+1):
            b=n-a
            reachable[a,b]={s^flip for da,db,flip in edges if a>=da and b>=db
                            for s in reachable[a-da,b-db]}
    active={(a,b):states & reachable[A-a,B-b] for (a,b),states in reachable.items()}
    return edges,active


def fiber(L,M,A,B,x):
    """[u^A v^B] log lambda, at integer q=x, using a common integer denominator."""
    if (L<=1 and A) or (M<=1 and B):
        return 0
    edges,active=geometry(L,M,A,B)
    qpow=[x**k for k in range(L*M//2+1)]
    den=lcm(*(1-v for v in qpow[1:]))
    inverse=[0]+[den//(1-v) for v in qpow[1:]]
    vectors={(0,0):{0:1}}
    lam,log={},{}
    previous_edges={(0,0):[{0:1}]*(len(edges)+1)}
    for n in range(1,A+B+1):
        current_edges={}
        for a in range(max(0,n-B),min(A,n)+1):
            b=n-a
            states=active[a,b]
            prefixes=[{}]
            acc={}
            for e,(da,db,flip) in enumerate(edges):
                if a>=da and b>=db:
                    for st,val in previous_edges[a-da,b-db][e].items():
                        dest=st^flip
                        if dest in states:
                            acc[dest]=acc.get(dest,0)+val
                prefixes.append(acc.copy())
            value=acc.get(0,0)
            lower=[(u,w,t) for (u,w),t in lam.items() if t and u<=a and w<=b]
            vec={}
            for st in states-{0}:
                k=st.bit_count()//2
                rhs=qpow[k]*acc.get(st,0)
                for u,w,t in lower:
                    rhs-=t*vectors[a-u,b-w].get(st,0)
                if rhs:
                    vec[st]=rhs*inverse[k]
            vectors[a,b]=vec
            lam[a,b]=value
            log[a,b]=n*value-den*sum(t*log[a-u,b-w] for u,w,t in lower)
            current_edges[a,b]=[]
            for prefix in prefixes:
                step=vec.copy()
                for st,val in prefix.items():
                    step[st]=step.get(st,0)+den*val
                current_edges[a,b].append(step)
        previous_edges=current_edges
    return Fraction(log[A,B],(A+B)*den**(A+B-1))


def bulk_row(x,k):
    return fiber(2,k+1,2,2*k,x)-fiber(2,k,2,2*k,x)


def newton_interpolant(data):
    t=sp.Dummy()
    val=[y for x,y in data]
    result=sp.Poly(0,t,domain=sp.QQ)
    term=sp.Poly(1,t,domain=sp.QQ)
    for j,(x,_) in enumerate(data):
        result+=term*sp.Rational(val[0])
        val=[(b-a)/(data[i+j+1][0]-data[i][0]) for i,(a,b) in enumerate(zip(val,val[1:]))]
        term*=sp.Poly(t-sp.Rational(x),t,domain=sp.QQ)
    return result


def coeffs(poly):
    return [int(c) for c in reversed(poly.all_coeffs())]


if __name__=="__main__":
    known={(r["j"],r["k"]):r for r in json.loads((root/"CyclotomicJet134-order6.json").read_text())["rows"]}
    row=known[1,5]
    for x in (2,5):
        pre=bulk_row(x,5)
        assert pre==Fraction(int(polynomial(row["numerator"]).subs(q,x)),
                             int(polynomial(row["denominator"]).subs(q,x)))
    D=common_denominator(7)
    degree=D.degree()
    assert degree==34
    raw=[]
    for x in range(2,20):
        y=bulk_row(x,6)
        raw.append((x,y))
        print("exact sample",x,flush=True)
    samples=[(Fraction(x)+Fraction(1,x),y*int(D.eval(x))/x**17) for x,y in raw]
    U=newton_interpolant(samples)
    N=sp.Poly(sum(U.nth(i)*q**(17-i)*(q*q+1)**i for i in range(18)),q,domain=sp.QQ)
    assert all(N.nth(i)==N.nth(34-i) for i in range(35))
    num,den=sp.fraction(sp.cancel(N.as_expr()/D.as_expr()))
    num,den=sp.Poly(num,q),sp.Poly(den,q)
    if den.eval(0)<0:
        num,den=-num,-den
    checks=[]
    # Elementary section bound, independent of the new resonant bound.
    # A degree-14 logarithmic jet on 14 sites has denominator dividing the
    # universal lcm(1-q^h, h=1..7)^13 of degree 234, and is bounded at infinity.
    # 118 samples and their reciprocals force equality as rational functions.
    elementary=sp.prod(sp.cyclotomic_poly(r,q) for r in range(1,8))**13
    assert sp.Poly(elementary,q).degree()==234
    assert sp.Poly(elementary,q).rem(den).is_zero
    for x in [*range(20,120),-2]:
        value=bulk_row(x,6)
        assert value==Fraction(int(num.eval(x)),int(den.eval(x)))
        checks.append(x)
    first=first_terms(coeffs(num),coeffs(den),20)
    boundary=known[0,6]
    assert first[0]==first_terms(boundary["numerator"],boundary["denominator"],1)[1]
    for i in range(1,6):
        partner=known[1,i]
        assert first[i]==first_terms(partner["numerator"],partner["denominator"],6)[6]
    result={"j":1,"k":6,"grade":7,"variable":"q=tanh(K_long)^2",
            "numerator":coeffs(num),"denominator":coeffs(den),
            "reconstruction_samples":list(range(2,20)),"holdout_samples":checks,
            "elementary_uniqueness_certificate":
                "118 distinct integers q=2..119 and their reciprocals give 236 zeros "
                "for a numerator of degree at most 234 over the universal finite-section denominator.",
            "axis_symmetry_crosscheck":"c_{i,1,6}, i=0..5",
            "first_coefficients":[str(v) for v in first]}
    (root/"Reciprocal135_R16.json").write_text(json.dumps(result,indent=2)+"\n")
    print("reduced denominator:",sp.factor(den.as_expr()),flush=True)
    print("c_{i,1,6} i=0..10:",*[str(v) for v in first[:11]],flush=True)
