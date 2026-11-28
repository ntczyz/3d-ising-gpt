"""Exact source polynomials for a 3 x 3 x 2 Ising slab with a tunable central bond."""
from collections import Counter
from itertools import product

import sympy as sp


def source_tables():
    points = list(product(range(3), range(3), range(2)))
    index = {p: i for i, p in enumerate(points)}
    center = ((1, 1, 0), (1, 1, 1))
    adjacency = [[] for _ in points]
    edges = []
    for p in points:
        for axis in range(3):
            q = tuple(x + (i == axis) for i, x in enumerate(p))
            if q not in index or (p, q) == center:
                continue
            u, v = index[p], index[q]
            adjacency[u].append((v, len(edges)))
            adjacency[v].append((u, len(edges)))
            edges.append((u, v))
    # The tree path from the root to a vertex represents a particular
    # solution of the degree-parity constraints. Non-tree bonds give a basis.
    paths = {0: 0}
    tree = set()
    queue = [0]
    for u in queue:
        for v, e in adjacency[u]:
            if v not in paths:
                paths[v] = paths[u] ^ (1 << e)
                tree.add(e)
                queue.append(v)
    cycles = [0]
    for e, (u, v) in enumerate(edges):
        if e not in tree:
            g = (1 << e) ^ paths[u] ^ paths[v]
            cycles += [s ^ g for s in cycles]
    assert len(cycles) == 2**15
    t, w = sp.symbols('t w')
    terminals = [index[p] for p in [(0,0,0),(1,0,0),(1,1,0),(0,1,0)]]
    chord = paths[index[center[0]]] ^ paths[index[center[1]]]
    def poly(m):
        counts = Counter((s ^ m).bit_count() for s in cycles)
        return sum(v*t**k for k, v in counts.items())
    answer = {}
    for mask in (0, 3, 12, 5, 10, 9, 6, 15):
        m = 0
        for i, v in enumerate(terminals):
            if mask & (1<<i):
                m ^= paths[v]
        answer[mask] = poly(m) + w*poly(m ^ chord)
    return t, w, answer


if __name__ == '__main__':
    t,w,z = source_tables()
    defect = sp.Poly(z[0]*z[15]-z[3]*z[12]+z[5]*z[10]-z[9]*z[6],w)
    for k in range(3):
        print('central bond power',k,sp.factor(defect.nth(k)))
    physical = sp.Poly(defect.as_expr().subs(w,t),t)
    print('lowest nonzero term:',physical.terms()[-1])
