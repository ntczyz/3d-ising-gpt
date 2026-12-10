"""Exact symbol-preserving transfer by a uniform polynomial denominator.

Requires python-flint and SymPy. Run with --order 5 (or 3,4 for regression).
The coefficient truncation is only in the transverse activities.
"""
from functools import cache
from flint import fmpz_poly as Poly
import sympy as sp

x = sp.Symbol("q")
ZERO, ONE = Poly([]), Poly([1])


def symbolic(poly):
    return sp.Poly.from_list([int(c) for c in reversed(poly.coeffs())],x).as_expr()


@cache
def jet(L,M,A,B):
    """[a^A b^B] log(lambda), where lambda(0,0)=1."""
    if L <= 0 or M <= 0 or (L==1 and A) or (M==1 and B):
        return sp.Integer(0)
    edges = []
    for j in range(M):
        for i in range(L):
            s = i+L*j
            if i+1<L:
                edges.append((1,0,(1<<s)^(1<<(s+1))))
            if j+1<M:
                edges.append((0,1,(1<<s)^(1<<(s+L))))
    maxk = L*M//2
    den = ONE
    for k in range(1,maxk+1):
        den *= Poly.cyclotomic(k)
    divide = [None] + [den//(ONE-ONE.left_shift(k)) for k in range(1,maxk+1)]
    reach = {(0,0): {0}}
    for n in range(1,A+B+1):
        for a in range(max(0,n-B),min(A,n)+1):
            b = n-a
            reach[a,b] = {s^flip for da,db,flip in edges if da<=a and db<=b
                          for s in reach[a-da,b-db]}
    # v[n] is numerator over den^n. lam[n], elog[n] use den^(n-1).
    vac = {0:ONE}
    v = {(0,0):vac}
    lam, elog = {}, {}
    old = {(0,0):[vac]*(len(edges)+1)}
    for n in range(1,A+B+1):
        new = {}
        for a in range(max(0,n-B),min(A,n)+1):
            b = n-a
            states = reach[a,b] & reach[A-a,B-b]
            acc = {}
            prefixes = [{}]
            for ie,(da,db,flip) in enumerate(edges):
                if da<=a and db<=b:
                    for s,val in old[a-da,b-db][ie].items():
                        out = s^flip
                        if out in states:
                            acc[out] = acc.get(out,ZERO)+val
                prefixes.append(dict(acc))
            val = acc.get(0,ZERO)
            previous = [(u,w,c) for (u,w),c in lam.items() if u<=a and w<=b and c]
            vec = {}
            for s in states-{0}:
                k = s.bit_count()//2
                rhs = acc.get(s,ZERO).left_shift(k)
                for u,w,c in previous:
                    other = v[a-u,b-w].get(s)
                    if other:
                        rhs -= c*other
                if rhs:
                    vec[s] = rhs*divide[k]
            v[a,b] = vec
            lam[a,b] = val
            elog[a,b] = n*val - den*sum((c*elog[a-u,b-w] for u,w,c in previous),ZERO)
            new[a,b] = []
            for pref in prefixes:
                merged = dict(vec)
                for s,z in pref.items():
                    merged[s] = merged.get(s,ZERO)+den*z
                new[a,b].append(merged)
        old = new
    numerator = elog[A,B]
    denominator = (A+B)*den**(A+B-1)
    gcd = numerator.gcd(denominator)
    return symbolic(numerator//gcd)/symbolic(denominator//gcd)


def bulk(j,k):
    return sp.factor(sum((-1)**(a+b)*jet(j+1-a,k+1-b,2*j,2*k)
                        for a in range(2) for b in range(2)))


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--order",type=int,default=5)
    p.add_argument("--json", help="Export all grades 1 through order, with j<=k.")
    n = p.parse_args().order
    json_path = p.parse_args().json
    if json_path:
        from pathlib import Path
        import json
        rows = []
        for grade in range(1,n+1):
            for j in range(grade//2+1):
                k = grade-j
                num,den = sp.fraction(bulk(j,k))
                if den.subs(x,0)<0:
                    num,den=-num,-den
                def coefficients(expr):
                    return [int(c) for c in reversed(sp.Poly(expr,x).all_coeffs())]
                rows.append({"j":j,"k":k,"numerator":coefficients(num),"denominator":coefficients(den)})
        Path(json_path).write_text(json.dumps({"variable":"q=tanh(K_long)^2",
            "coefficient_order":"ascending powers of q; arrays start at constant",
            "normalization":"R[j,k] of reduced pressure times y_horizontal^(2j)*y_vertical^(2k); R[k,j]=R[j,k]; constant zero",
            "rows":rows},indent=2),encoding="utf8")
    total = sp.Integer(0)
    for j in range(n//2+1):
        k = n-j
        c = bulk(j,k)
        print(f"R[{j},{k}] =", c,flush=True)
        total += (1 if j==k else 2)*c
    total = sp.factor(total)
    print("T =",total)
    for r in (2,3):
        rootpoly = sp.cyclotomic_poly(r,x)
        num,den = sp.fraction(total)
        order = 0
        while sp.rem(den,rootpoly,x)==0:
            den=sp.quo(den,rootpoly,x)
            order+=1
        if order:
            normalized = sp.quo(1-x**r,rootpoly,x)**order*num*sp.invert(den,rootpoly,x)
            print(f"r={r} pole order={order}, normalized=",sp.rem(normalized,rootpoly,x))
