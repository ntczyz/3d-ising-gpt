"""One four-bond interface surrounded by any number of two-bond interfaces."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import json


def compare(width, height, t, limit):
    sites = width*height
    states = range(1 << sites)
    edges = [(i,j) for i,j in combinations(range(sites),2)
             if abs(i%width-j%width) + abs(i//width-j//width) == 1]
    weights = [1]*len(states)
    for a,b in edges:
        for s in states:
            same = (s >> a ^ s >> b) & 1 == 0
            weights[s] *= t.denominator + (t.numerator if same else -t.numerator)
    mass = sum(weights)
    C = [Q(sum(w*(-1)**((s&p).bit_count()) for s,w in enumerate(weights)),mass)
         for p in states]
    ports = [p for p in states if p.bit_count() == 2]
    quads = [p for p in states if p.bit_count() == 4]
    c = [C[p] for p in ports]
    d = [C[p] for p in quads]
    assert C[0] == 1

    def traced(source, previous):
        return [sum((C[p^q]-C[p]*C[q])*v for q,v in zip(ports,previous))
                for p in source]

    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))

    v, four, twice = [c], [d], [[a*b for a in c for b in c]]
    for _ in range(limit):
        four.append(traced(quads, v[-1]))
        v.append(traced(ports, v[-1]))
        twice.append([a*j+i*b for a,i in zip(c,v[-1]) for b,j in zip(c,v[-1])])

    # Independent spin transfer. Coefficient of s^k in (1+s)^(N-m)(1-s)^m.
    def element(k, m):
        return sum((-1)**j*comb(m,j)*comb(sites-m,k-j)
                   for j in range(max(0,k-sites+m), min(m,k)+1))
    layers = {p:[element(2*p,m) for m in range(sites+1)] for p in (0,1,2)}

    @cache
    def raw(alpha):
        vector = weights.copy()
        for p in alpha:
            poly = layers[p]
            vector = [w*sum(old*poly[(s^r).bit_count()] for r,old in enumerate(vector))
                      for s,w in enumerate(weights)]
        return Q(sum(vector),mass**(len(alpha)+1))

    @cache
    def logarithm(alpha):
        if not any(alpha):
            return Q(0)
        pivot = next(i for i,a in enumerate(alpha) if a)
        value = raw(alpha)
        for beta in product(*(range(a+1) for a in alpha)):
            if beta[pivot] and beta != alpha:
                rest = tuple(a-b for a,b in zip(alpha,beta))
                value -= Q(beta[pivot],alpha[pivot])*logarithm(beta)*raw(rest)
        return value

    rows = {}
    for n in range(limit+1):
        for k in range(n+1):
            l = n-k
            exact = logarithm((1,)*k+(2,)+(1,)*l)
            candidate = dot(four[k],four[l]) - dot(twice[k],twice[l])/2
            assert exact == candidate, (width,height,n,k,exact,candidate)
            rows[f"{k},{l}"] = str(exact)
    return rows


if __name__ == "__main__":
    out = {}
    for w,h,t,m in ((2,2,Q(1,5),5),(3,2,Q(1,4),4)):
        key = f"{w}x{h};t={t}"
        out[key] = compare(w,h,t,m)
        print(key, len(out[key]), "physical spin comparisons passed")
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
