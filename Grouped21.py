"""Exact theta graph from adjacent squares embedded in the cubic lattice."""
from fractions import Fraction as Q
from itertools import product

u, v = (0, 0, 0), (1, 0, 0)
upper = (u, (0, 1, 0), (1, 1, 0), v)
lower = (u, (0, 0, 1), (1, 0, 1), v)
edges = list(zip(upper, upper[1:])) + list(zip(lower, lower[1:])) + [(u,v)]
vertices = sorted(set(upper + lower))
assert all(sum(abs(a-b) for a,b in zip(x,y))==1 for x,y in edges)

def covariance(t, c):
    z = A = B = AB = 0
    for values in product((-1,1),repeat=len(vertices)):
        s = dict(zip(vertices, values))
        e = [s[x]*s[y] for x,y in edges]
        w = 1
        for x,y in zip(e,[t]*6+[c]):
            w *= 1+x*y
        f,g = sum(e[:3]),sum(e[3:6])
        z += w
        A += f*w
        B += g*w
        AB += f*g*w
    return AB/z-A*B/z**2

if __name__ == '__main__':
    t = Q(9,41)
    for c in [0,t/2,t]:
        z = 1+t**6+2*t**3*c
        response = 9*(1-t**2)**2*t**4*(1-c**2)/z**2
        assert covariance(t,c)==response
        print(c, float(response))
