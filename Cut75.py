"""One outer-face cut and the first boundary Pfaffian defect after transfer."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

from Interface74 import sources


def pfaffians(order, c):
    @lru_cache(None)
    def pf(s):
        vertices = [i for i in order if s >> i & 1]
        if not vertices:
            return F(1)
        i, *others = vertices
        return sum((-1)**k * c[(1<<i) | (1<<j)] * pf(s^(1<<i)^(1<<j))
                   for k,j in enumerate(others))
    return pf


def verify_cut():
    t = F(5,23)
    c = sources(3,3)
    c = [F(v,c[0]) for v in c]
    edge = 3  # Remove 0--1. Vertex 3 is visited twice on the outer face.
    h = [(v-t*c[s^edge])/(1-t*c[edge]) for s,v in enumerate(c)]
    order = [0,3,4,1,2,5,8,7,6]
    pf = pfaffians(order,h)
    for s in range(512):
        if s.bit_count()%2 == 0:
            assert pf(s) == h[s]
            assert (pf(s)+t*pf(s^edge))/(1+t*pf(edge)) == c[s]


def feedback():
    c = sources(3,3)
    outer = [0,1,2,5,8,7,6,3]
    def first(s):  # numerator at orders u^0 and u^2, common denominator c[0]^2
        return c[0]*c[s], sum(c[a]*c[a^s] for a in range(512) if a.bit_count()==2)
    def product(a,b):
        v,w = first(a)
        z,y = first(b)
        return v*z, w*z+v*y
    results = []
    for q in combinations(outer,4):
        i,j,k,l = [1<<s for s in q]
        terms = [product(i+j+k+l,0),product(i+j,k+l),product(i+k,j+l),product(i+l,j+k)]
        assert sum(v*s for (v,_),s in zip(terms,[1,-1,1,-1])) == 0
        gap = F(sum(w*s for (_,w),s in zip(terms,[1,-1,1,-1])),c[0]**4)
        results.append((gap,q))
    print("strictly positive u^2 defects",sum(v>0 for v,q in results),"/",len(results))
    print("four corners",next(v for v,q in results if q==(0,2,8,6)))
    print("largest",max(results))


if __name__ == "__main__":
    verify_cut()
    feedback()
