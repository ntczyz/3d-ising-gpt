"""Independent spin sum and cofacial principal-minor checks at exp(-2K)=9/14."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd

import sympy as sp
from Collective70 import plane


def sources(h, w):
    weights = plane(h, w, 9, 14)
    return [sum((-1)**((s & mask).bit_count()) * v for s, v in enumerate(weights))
            for mask in range(1 << (h*w))]


def interface(c):
    a = [0] * ((len(c).bit_length()-1)//2+1)
    for mask, val in enumerate(c):
        assert mask.bit_count() % 2 == 0 or val == 0
        a[mask.bit_count()//2] += val**2
    return [v//gcd(*a) for v in a]


def boundary_test(w):
    c = sources(2, w)
    a = interface(c)
    order = list(range(w)) + list(reversed(range(w, 2*w)))
    k = sp.zeros(2*w)
    for i, j in combinations(range(2*w), 2):
        k[i,j] = sp.Rational(c[(1 << order[i]) | (1 << order[j])], c[0])
        k[j,i] = -k[i,j]
    poly = k.charpoly().all_coeffs()
    assert list(poly[::2]) == [sp.Rational(v, a[0]) for v in a]
    assert all(v == 0 for v in poly[1::2])


def check_three_planes():
    c = sources(2, 3)
    cor = [F(v, c[0]) for v in c]
    supports = [[s for s in range(64) if s.bit_count() == 2*k] for k in range(4)]
    def cov(i,j):
        return sum(cor[a]*cor[b]*(cor[a^b]-cor[a]*cor[b])
                   for a in supports[i] for b in supports[j])
    S,B = [sum(cor[a]**2 for a in supports[i]) for i in (1,2)]
    P = cov(1,1)
    expected = cov(2,2)+2*cov(1,3)-4*S*cov(1,2)+(3*S*S-2*B)*P-P*P/2
    x = sp.Symbol("x")
    weights = plane(2, 3, 9, 14)
    local = [[sum((-1)**((s&a).bit_count())*cor[a] for a in group)
              for group in supports] for s in range(64)]
    m3 = [sum(F(w,sum(weights))*sum(f[i]*f[k-i] for i in range(4) if 0<=k-i<4)
              for w,f in zip(weights,local)) for k in range(5)]
    m2 = [sum(cor[a]**2 for a in group) for group in supports]
    def log_coeff(a):
        # [x^4] log(1+z), evaluated as truncated polynomial arithmetic.
        z = sum(sp.Rational(v)*x**k for k,v in enumerate(a) if k)
        return sum((-1)**(j+1)*(z**j).expand().coeff(x,4)/j for j in range(1,5))
    assert log_coeff(m3)-2*log_coeff(m2) == expected


if __name__ == "__main__":
    for width in (3,5):
        boundary_test(width)
    check_three_planes()
    a = interface(sources(3,3))
    x = sp.Symbol("x")
    assert sp.discriminant(sum(v*x**i for i,v in enumerate(a)), x) < 0
    print("2x3 and 2x5 cofacial tests, 2x3 third plane, 3x3 discriminant passed")
    print(a)
