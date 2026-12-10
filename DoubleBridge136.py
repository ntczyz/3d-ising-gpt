"""Doubled endpoints and an arbitrary singly marked bridge in a finite Ising tube."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb


def check(width, height, t, mmax):
    area = width*height
    states = range(1 << area)
    edges = [(i,i+1) for i in range(area) if i%width+1 < width]
    edges += [(i,i+width) for i in range(area-width)]
    weights = []
    for s in states:
        broken = sum(((s>>i)^(s>>j)) & 1 for i,j in edges)
        weights.append((t.denominator-t.numerator)**broken *
                       (t.denominator+t.numerator)**(len(edges)-broken))
    Z = sum(weights)
    C = [F(sum(w*(-1)**((s&p).bit_count()) for s,w in zip(states,weights)),Z) for p in states]
    pairs = [p for p in states if p.bit_count()==2]
    quads = [q for q in states if q.bit_count()==4]
    S = sum(C[p]**2 for p in pairs)
    def gamma(p,q):
        return C[p^q]-C[p]*C[q]
    b = [sum(gamma(p,q)*C[q] for q in quads) - S*sum(gamma(p,q)*C[q] for q in pairs)
         for p in pairs]

    # Independent computation in the original occupation-free spin variables.
    # A marked interface depends only on the Hamming distance between planes.
    def seam(k,d):
        return sum((-1)**a*comb(d,a)*comb(area-d,k-a)
                   for a in range(max(0,k+d-area),min(d,k)+1))
    edge = [[[seam(2*k,(s^r).bit_count()) for r in states] for s in states] for k in range(3)]
    @cache
    def layer(alpha):
        if not alpha:
            return weights
        v = layer(alpha[:-1])
        if alpha[-1]==0:
            total = sum(v)
            return [w*total for w in weights]
        return [w*sum(a*x for a,x in zip(row,v)) for w,row in zip(weights,edge[alpha[-1]])]
    @cache
    def moment(alpha):
        return F(sum(layer(alpha)),Z**(1+len(alpha)))
    @cache
    def log(alpha):
        p = next(i for i,a in enumerate(alpha) if a)
        value = alpha[p]*moment(alpha)
        for beta in product(*(range(a+1) for a in alpha)):
            if beta[p] and beta != alpha:
                rest=tuple(a-d for a,d in zip(alpha,beta))
                value -= beta[p]*log(beta)*moment(rest)
        return value / alpha[p]

    v = b
    for m in range(1,mmax+1):
        value = sum(x*y for x,y in zip(b,v))
        actual = log((2,)+(1,)*m+(2,))
        assert value == actual and value >= 0
        print(width,height,str(t),m,str(value))
        v = [sum(gamma(p,q)*y for q,y in zip(pairs,v)) for p in pairs]


if __name__ == '__main__':
    for case in ((2,2,F(1,5),5),(3,2,F(1,5),4),(3,2,F(1,4),4)):
        check(*case)
