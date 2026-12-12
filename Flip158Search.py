from Flip156 import corner
from itertools import product
import sympy as sp
from sympy.polys.galoistools import gf_ddf_zassenhaus, gf_gcd, gf_diff
from sympy.polys.domains import ZZ


def split(n):
    A=corner(2,n,2,9)[0][0]
    w=list(product(range(4),repeat=n))
    z=[w.index(tuple([0,2,1,3][i] for i in a)) for a in w]
    assert A==A.extract(z,z)
    E=[i for i,k in enumerate(z) if i<=k]
    O=[i for i,k in enumerate(z) if i<k]
    M=sp.Matrix([[A[i,j]+(A[i,z[j]] if z[j]!=j else 0) for j in E] for i in E])
    B=sp.Matrix([[A[i,j]-A[i,z[j]] for j in O] for i in O])
    assert M.rows==2**(2*n-1)+2**(n-1) and B.rows==4**n-M.rows
    return [[int(v) for v in X.charpoly().all_coeffs()] for X in (M,B)]


def degs(g,p):
    return sorted(j for u,j in gf_ddf_zassenhaus(g,p,ZZ) for _ in range((len(u)-1)//j))


def patterns(e,o,p):
    a,b=[x%p for x in e],[x%p for x in o]
    if min(a[-1],b[-1])==0 or len(gf_gcd(a,b,p,ZZ))>1 or any(len(gf_gcd(v,gf_diff(v,p,ZZ),p,ZZ))>1 for v in (a,b)):
        return [],[]
    return degs(a,p),degs(b,p)



def check(n,primes,factors):
    e,o=split(n)
    x=sp.Symbol('x')
    E=sp.Poly.from_list(e,x)
    O=sp.Poly.from_list(o,x)
    P=E*O
    assert P.gcd(P.diff()).degree()==0 and P.gcd(P.compose(sp.Poly(-x,x))).degree()==0
    degrees=[[d.degree() for d,_ in g.factor_list()[1]] for g in (E,O)]
    print("n",n,"degrees over the rationals",degrees)
    assert degrees==factors
    for p,expected in primes.items():
        assert sp.isprime(p)
        a,b=patterns(e,o,p)
        print("  p",p,"degrees over F_p",a,b)
        assert (a,b)==expected


if __name__=="__main__":
    check(1,{19:([3],[1]),13:([1,2],[1])},[[3],[1]])
    check(2,{181:([10],[1,1,1,3]),31:([1,9],[1,1,1,1,2]),43:([2,3,5],[1,5])},[[10],[1,5]])
    check(3,{347:([1,35],[1,1,3,3,9,11]),2609:([1,1,1,2,3,5,23],[1,1,7,19])},[[1,35],[7,21]])

