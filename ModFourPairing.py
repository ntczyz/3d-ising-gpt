"""Independent Pfaffian and high-temperature tests on finite cubic graphs."""

from functools import lru_cache
from itertools import combinations, product


def grid_edges(shape):
    vertices = list(product(*(range(n) for n in shape)))
    return [(i, j) for i, a in enumerate(vertices) for j, b in enumerate(vertices)
            if i < j and sum(abs(s-t) for s, t in zip(a, b)) == 1]


def signed_pfaffian(edges, weights):
    # Each half-edge carries either w_e or 1; the two together carry w_e.
    vertices = [v for edge in edges for v in edge]
    factors = [w for weight in weights for w in (weight, 1)]
    n = len(vertices)

    @lru_cache(None)
    def pf(mask):
        if not mask:
            return 1
        first = (mask & -mask).bit_length() - 1
        tail = mask ^ (1 << first)
        rest, sign, total = tail, 1, 0
        while rest:
            bit = rest & -rest
            j = bit.bit_length() - 1
            entry = 1 if first // 2 == j // 2 else 0
            if vertices[first] == vertices[j]:
                entry = factors[first] * factors[j]
            if entry:
                total += sign * entry * pf(tail ^ bit)
            sign = -sign
            rest ^= bit
        return total

    return pf((1 << n) - 1)


def check(shape, weights):
    edges = grid_edges(shape)
    inversions = [(i, j) for i, j in combinations(range(len(edges)), 2)
                  if sum(a > b for a in edges[i] for b in edges[j]) % 2]
    even, signed = 0, 0
    for mask in range(1 << len(edges)):
        boundary, weight = 0, 1
        for i, (a, b) in enumerate(edges):
            if mask >> i & 1:
                boundary ^= (1 << a) | (1 << b)
                weight *= weights[i]
        if boundary == 0:
            even += weight
            parity = sum((mask >> i & 1) * (mask >> j & 1)
                         for i, j in inversions) % 2
            signed += (-1 if parity else 1) * weight

    @lru_cache(None)
    def deleted(indices):
        return signed_pfaffian(edges, [0 if i in indices else w
                                       for i, w in enumerate(weights)])

    direct_pf = deleted(())
    assert signed == direct_pf
    defect = sum(direct_pf - deleted((i,)) - deleted((j,)) + deleted((i, j))
                 for i, j in inversions)
    assert (direct_pf + 2 * defect - even) % 4 == 0
    return even, direct_pf, defect


if __name__ == "__main__":
    for shape in [(2, 2, 1), (3, 2, 1), (2, 2, 2)]:
        m = len(grid_edges(shape))
        for weights in ([1]*m, [2*i + 1 for i in range(m)]):
            print(shape, weights, check(shape, weights))
