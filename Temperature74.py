"""Reconstruct the interface at symbolic in-plane t and factor its discriminant."""
from collections import Counter
from itertools import combinations

import sympy as sp


def polynomials():
    t = sp.Symbol("t")
    edges = [(i,i+1) for i in range(9) if i%3 < 2] + [(i,i+3) for i in range(6)]
    source = [Counter() for _ in range(512)]
    for k in range(13):
        for subset in combinations(edges,k):
            s = 0
            for i,j in subset:
                s ^= (1 << i) | (1 << j)
            source[s][k] += 1
    groups = [Counter() for _ in range(5)]
    for s, terms in enumerate(source):
        groups[s.bit_count()//2][tuple(sorted(terms.items()))] += 1
    return [sp.expand(sum(count*sum(n*t**j for j,n in terms)**2
                          for terms,count in group.items())) for group in groups]


if __name__ == "__main__":
    a,b,c,d,e = polynomials()
    t = sp.Symbol("t")
    I = sp.Poly(12*a*e-3*b*d+c*c,t)
    J = sp.Poly(72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3,t)
    delta = 4*I**3-J**2
    _, factors = sp.factor_list(delta)
    for poly,m in factors:
        print(poly.degree(),m,poly.as_expr() if poly.degree()<10 else
              ("number of roots on [0,1]",poly.count_roots(0,1)))
        if poly.degree()>10:
            for interval,mult in poly.intervals(eps=sp.Rational(1,10**7),inf=0,sup=1):
                print(interval,mult,tuple(map(float,interval)))
    print("signs at 0.01, 5/23 and 1:", [sp.sign(delta.eval(z)) for z in
           (sp.Rational(1,100),sp.Rational(5,23),1)])
    # Map [0,infinity) to [1/5,11/50). Every transformed coefficient is negative.
    v = sp.Poly(t,t)
    num, den = 10+11*v, 50+50*v
    out, denpow = sp.Poly(0,t), sp.Poly(1,t)
    for k in delta.all_coeffs():
        out = out*num + k*denpow
        denpow *= den
    assert out.degree() == delta.degree() and all(k<0 for k in out.all_coeffs())
    print("negative-coefficient interval certificate on [1/5,11/50]", out.degree())
