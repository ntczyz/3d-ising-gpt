"""All temperature orders of the first-reached part of the fourth band.
Return R,S with B_n=R+S/sqrt(1-4*x) where x=tanh(K)^2.
This is only the leading 24 and the single outer shell at each higher order.
Pure Python using exact fractions. No finite-temperature truncation is used.
"""
from fractions import Fraction as F
from math import comb
import argparse
import json


def coordinates(n, x):
    """Fixed number of rational registers. The cost per step depends on bit size."""
    if n < 0:
        raise ValueError("nonnegative integer distance required")
    x = F(x)
    if not 0 <= x < F(1, 4):
        raise ValueError("the real high-temperature branch requires 0 <= x < 1/4")
    if not x:
        return F(24 + 64*(n+2)), F(-64*(n+2))
    d = 1-4*x
    e = 1-x
    r, rr = F(1), 1/d
    g, gg = x/e, 2*x/(e*e)
    u, v, p = F(0), F(0), g
    for j in range(n+2):
        du, dv = 4*rr-2*g, -4*r
        u, v = u+du, v+dv
        if j == n:
            prior_u, prior_v = du, dv
        if j == n+1:
            return 4*(du-prior_u)/x+8*(u+p), 4*(dv-prior_v)/x+8*v
        p += gg
        r, rr = rr, ((2*j+3)*rr-(j+1)*r)/((j+2)*d)
        g, gg = gg, (2*gg-g)/e
    raise RuntimeError("unreachable")


def closed(n, x):
    """Independent finite binomial sums, with no advance in n."""
    x = F(x)
    def r(j):
        return sum(comb(j, 2*i)*comb(2*i, i)*x**i
                   for i in range(j//2+1))/(1-4*x)**j
    def g(j):
        return x*sum(comb(j+1, 2*i+1)*x**i
                     for i in range(j//2+1))/(1-x)**(j+1)
    first = (16*(r(n+2)-r(n+1))-8*(g(n+1)-g(n)))/x
    first += 32*sum(r(i) for i in range(1, n+3))-8*sum(g(i) for i in range(n+2))
    second = -16*(r(n+1)-r(n))/x-32*sum(r(i) for i in range(n+2))
    return first, second


def coefficients(last, order):
    """Read jets of R,S and B_n from their finite binomial formulas.
    Coefficient operations use integers. Preserve one extra slot before /x.
    """
    def choose(i, j):
        return comb(i, j) if 0 <= j <= i else 0
    def r(j, k):
        if j == 0:
            return int(k == 0)
        return sum(comb(j, 2*i)*comb(2*i, i)*comb(j+k-i-1, k-i)*4**(k-i)
                   for i in range(min(j//2, k)+1))
    def g(j, k):
        return sum(comb(j+1, 2*i+1)*choose(j+k-i-1, k-i-1)
                   for i in range(min(j//2, k-1)+1))
    R = [[r(j,k) for k in range(order+2)] for j in range(last+3)]
    G = [[g(j,k) for k in range(order+2)] for j in range(last+2)]
    for n in range(last+1):
        first, second = [], []
        for k in range(order+1):
            val = 16*(R[n+2][k+1]-R[n+1][k+1])-8*(G[n+1][k+1]-G[n][k+1])
            first.append(val+32*sum(row[k] for row in R[1:n+3])
                         -8*sum(row[k] for row in G[:n+2]))
            second.append(-16*(R[n+1][k+1]-R[n][k+1])
                          -32*sum(row[k] for row in R[:n+2]))
        whole = [first[k]+sum(second[k-i]*comb(2*i,i) for i in range(k+1))
                 for k in range(order+1)]
        yield n, first, second, whole


def test():
    from Evaluate188 import J, Jzero, read
    last, order = 40, 32
    checks = 0
    for n, a, b, y in coefficients(last, order):
        assert b[0] == -64*(n+2) and y[0] == 24
        assert coordinates(n, 0) == (a[0],b[0])
        for k in range(1, order+1):
            assert y[k] == J(k,n)
            if not n:
                assert y[k] == Jzero(k)
            if k <= 5 and n <= 8:
                assert y[k] == read('Cross')['planar'][str(k)]['by_n'][n]
            checks += 1
    pairs = 0
    for x in map(F, ['1/25','1/16','3/16','2/9','249/1000']):
        for n in (0,1,2,3,4,5,9,13,20,41):
            assert coordinates(n, x) == closed(n, x)
            pairs += 1
        a,b = coordinates(0,x)
        assert a == 24+144/(1-4*x)**2+16/(1-4*x)-32/(1-x)**2+16/(1-x)-16
        assert b == -96/(1-4*x)-32
    return dict(distance_max=last,order_max=order,positive_order_checks=checks,
                fraction_pairs=pairs,planar_agreements=45,zero_distance_closed_forms=5)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', type=int)
    p.add_argument('--x', required=True, type=F, help='x=tanh(K)^2, exact decimal or fraction')
    p.add_argument('--test', action='store_true')
    args = p.parse_args()
    if args.n < 0 or not 0 <= args.x < F(1,4):
        p.error('expected n >= 0 and 0 <= x < 1/4')
    R, S = coordinates(args.n,args.x)
    result = dict(n=args.n, x=str(args.x), formula='24+sum_{k>=1} J_k(n) x^k = R+S/sqrt(1-4*x)',
                  R=str(R), S=str(S), radicand=str(1-4*args.x),
                  contribution_to_c_n='x^(2*n+4) * (R+S/sqrt(1-4*x))')
    if args.test:
        if not __debug__:
            raise ValueError("assertions required for self-test")
        result['checks'] = test()
    print(json.dumps(result, indent=2))
