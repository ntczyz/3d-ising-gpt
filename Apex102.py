"""Count marked Ising numerator graphs in a free box from their vertex parity."""
from collections import defaultdict
from itertools import product
from math import comb


def marked_graphs(d, m, n, detour=0):
    vertices = list(product(range(d+1), range(-detour, m+detour+1), range(n+1)))
    index = {v: i for i, v in enumerate(vertices)}
    edges = []
    for i, v in enumerate(vertices):
        for axis in range(3):
            w = list(v)
            w[axis] += 1
            j = index.get(tuple(w))
            if j is not None:
                edges.append((i, j, axis, axis == 0 and v[1:] == (m, n)))
    end = {vertex: k for k, edge in enumerate(edges) for vertex in edge[:2]}
    sources = (1 << index[(0, 0, 0)]) | (1 << index[(d, 0, 0)])
    # At fixed apex the totals already force two crossings at every cut.
    budget = (d, 2*m + 2*detour, 2*n)
    states = {(sources, (0, 0, 0)): (1, 0)}
    for k, (i, j, axis, marked) in enumerate(edges):
        close = sum(1 << v for v in (i, j) if end[v] == k)
        updated = defaultdict(lambda: [0, 0])
        for (mask, used), (count, marks) in states.items():
            for take in (0, 1):
                if take and used[axis] == budget[axis]:
                    continue
                parity = mask ^ (((1 << i) | (1 << j)) if take else 0)
                if parity & close:
                    continue
                degree = list(used)
                degree[axis] += take
                row = updated[parity, tuple(degree)]
                row[0] += count
                row[1] += marks + count * take * marked
        states = updated
    return states[0, budget][1]


if __name__ == "__main__":
    for d, m, n in [(1, 0, 0), (3, 0, 0), (1, 1, 1), (2, 1, 1),
                    (3, 1, 1), (2, 2, 1), (1, 2, 2)]:
        actual = marked_graphs(d, m, n)
        expected = comb(m+n, m)**2 * comb(2*(m+n)+d, d-1)
        assert actual == expected, (d, m, n, actual, expected)
        print(d, m, n, actual)
    for d, m, n in [(1, 1, 1), (2, 1, 0), (2, 0, 1), (1, 2, 1)]:
        def leg(k):
            return comb(m+n+k, m) * comb(n+k, k)
        expected = sum(2 * leg(k) * ((n+k)*(n+k+1)) * leg(d-1-k)
                       for k in range(d)) // (m+1)
        actual = marked_graphs(d, m, n, detour=1)
        assert actual == expected, (d, m, n, actual, expected)
        print("detour", d, m, n, actual)
