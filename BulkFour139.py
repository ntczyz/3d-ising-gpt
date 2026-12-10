"""Four-key first feedback on the square lattice, using two exact enumerations."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from operator import xor
from functools import reduce


def edges(a, b, copies=1):
    result = []
    for copy in range(copies):
        for y in range(b):
            for x in range(a):
                v = copy * a * b + y * a + x
                if x + 1 < a:
                    result.append((1 << v) | (1 << (v + 1)))
                if y + 1 < b:
                    result.append((1 << v) | (1 << (v + a)))
    return result


def replicated_newton(a, b, copies):
    graph_edges = edges(a, b, copies)
    caps = [Counter() for _ in range(3)]
    two_edges = Counter()
    for e, f in combinations(graph_edges, 2):
        end = e ^ f
        two_edges[end] += 1
        if end.bit_count() == 4:
            caps[0][end] += 1
    for e, f, g in combinations(graph_edges, 3):
        end = e ^ f ^ g
        if end.bit_count() == 4:
            caps[1][end] += 1
    for e, f, g, h in combinations(graph_edges, 4):
        end = e ^ f ^ g ^ h
        if end.bit_count() == 4:
            caps[2][end] += 1

    v, u, z = caps
    hop = Counter()
    for q, multiplicity in v.items():
        for edge in graph_edges:
            target = q ^ edge
            if target.bit_count() == 4:
                hop[target] += multiplicity
    joined = sum(w * sum(c * v.get(q ^ boundary, 0) for q, c in v.items())
                 for boundary, w in two_edges.items())
    return (2 * sum(c * z[q] for q, c in v.items()) + sum(c*c for c in u.values()),
            2 * sum(c * u[q] for q, c in hop.items()) + joined,
            sum(c*c for c in hop.values()))


@cache
def newton(a, b):
    if a * b == 0:
        return (0, 0, 0)
    coeffs = list(zip(*(replicated_newton(a, b, q) for q in (1, 2, 3))))
    return tuple(3*x - Fraction(3*y, 2) + Fraction(z, 3) for x, y, z in coeffs)


def density(a, b):
    return tuple(x-y-z+w for x,y,z,w in
                 zip(newton(a,b), newton(a-1,b), newton(a,b-1), newton(a-1,b-1)))


def direct(a, b, m):
    """Sum single-copy edge configurations, then form log as X-X²/2+X³/3."""
    # A term with a particular source and a given horizontal degree represents
    # actual subsets of distinct edges. Each seam digit is half the number
    # of crossing edges (0, 1, or 2 pairs).
    graph_edges = edges(a, b)
    source = defaultdict(Counter)
    for h in range(min(6, len(graph_edges)) + 1):
        for subset in combinations(graph_edges, h):
            source[reduce(xor, subset, 0)][h] += 1
    state_masks = [q for q in range(1 << (a*b)) if q.bit_count() in (0, 2, 4)]
    pol = {(0, (0,)*m, 0): 1}
    for layer in range(m+1):
        nxt = defaultdict(int)
        for (previous, seam, h), c in pol.items():
            for q in state_masks if layer < m else [0]:
                key = (seam[:layer] + (q.bit_count()//2,) + seam[layer+1:]
                       if layer < m else seam)
                for t, w in source[previous ^ q].items():
                    if t+h <= 6:
                        nxt[q, key, t+h] += c*w
        pol = nxt
    nz = [(s, h, c) for (_, s, h), c in pol.items() if h]
    @cache
    def power(p, wanted, h):
        if p == 0:
            return int(h == 0 and not any(wanted))
        ans = 0
        for s, d, c in nz:
            if d <= h - 2*(p-1) and all(i <= j for i, j in zip(s, wanted)):
                ans += c * power(p-1, tuple(j-i for i, j in zip(s, wanted)), h-d)
        return ans
    return sum(Fraction((-1)**(p-1),p) * power(p,(2,)*m,6) for p in (1,2,3))


if __name__ == "__main__":
    for a,b in ((2,2), (2,3)):
        coeff = newton(a,b)
        for m in range(1,5):
            observed = direct(a,b,m)
            expected = sum(c * comb(m-1, j) for j, c in enumerate(coeff) if j < m)
            assert observed == expected, (a,b,m,observed,expected)
        print(f"direct log checked on {a}x{b}, m=1..4: {coeff}", flush=True)
    for a,b in ((3,3), (3,4), (4,4)):
        print(f"box {a}x{b} coefficients {newton(a,b)}", flush=True)
    square = density(4,4)
    assert square == (-76,-248,-272)
    assert density(5,4) == square
    print("bulk square, both 4x4 and 5x4 differences", square, flush=True)
