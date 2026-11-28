"""Exact open rectangles from spins; project to a geometric orbit indicator."""
from fractions import Fraction as F


def test(w, h):
    n = w*h
    states = list(range(1 << n))
    edges = [(i, i+1) for i in range(n) if i%w+1 < w]
    edges += [(i, i+w) for i in range(n-w)]
    cuts = [sum(((s >> i) ^ (s >> j)) & 1 for i,j in edges) for s in states]
    def build(r,x):
        return [[r**(cuts[i]+cuts[j])*x**((i^j).bit_count()) for j in states] for i in states]
    a = build(F(2,7),F(1,3))
    b = build(F(1,2),F(1,7))
    # For C4 square, use all adjacent-double-flip masks. On the longer
    # rectangle the set of all edge masks and complements is still invariant.
    orbit = {((1 << i) | (1 << j)) ^ flip for i,j in edges for flip in (0,2**n-1)}
    def entry(m,t):
        return sum(m[1][k] * sum(t[k][j] for j in orbit) for k in states)
    d = entry(a,b) - entry(b,a)
    if (w,h)==(2,2):
        r,s,x,y = F(2,7)**2,F(1,2)**2,F(1,3),F(1,7)
        assert d == 4*r*s*x*y*(x-y)*(r*s-1)**2*(x*y-1)
    assert (d==0) == (n==2)
    print(w,h,d)


if __name__ == "__main__":
    for rectangle in [(2,1), (2,2), (3,2)]:
        test(*rectangle)
