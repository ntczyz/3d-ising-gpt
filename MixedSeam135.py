"""Exact raw-spin and source-correlation checks for a single doubled seam."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def masks(count, size):
    return [sum(1 << i for i in sites) for sites in combinations(range(count), size)]


def raw_spin_test(width, height, t, flank):
    count = width * height
    configs = range(1 << count)
    edges = [(i, i + 1) for i in range(count) if i % width + 1 < width]
    edges += [(i, i + width) for i in range(count - width)]
    weights = []
    for s in configs:
        broken = sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges)
        weights.append((t.denominator - t.numerator)**broken
                       * (t.denominator + t.numerator)**(len(edges)-broken))
    mass = sum(weights)
    C = [F(sum(w * (-1)**((s & p).bit_count()) for s, w in enumerate(weights)), mass)
         for p in configs]
    P, Q = masks(count, 2), masks(count, 4)
    f, h = [[C[p] for p in P]], [[C[q] for q in Q]]
    for n in range(flank):
        def updated(s):
            return sum((C[s ^ p] - C[s]*C[p])*a for p, a in zip(P, f[n]))
        h.append([updated(q) for q in Q])
        f.append([updated(p) for p in P])
    S = dot(f[0], f[0])

    def vertical(distance, exponent):
        return sum((-1)**i * comb(distance, i) * comb(count-distance, 2*exponent-i)
                   for i in range(max(0, 2*exponent-count+distance), min(distance, 2*exponent)+1))
    seam = [[[vertical((s ^ r).bit_count(), k) for r in configs] for s in configs]
            for k in range(3)]

    @cache
    def spin_vector(powers):
        if not powers:
            return weights
        prev = spin_vector(powers[:-1])
        k = powers[-1]
        if k == 0:
            total = sum(prev)
            return [total*w for w in weights]
        return [w * dot(row, prev) for w, row in zip(weights, seam[k])]

    @cache
    def moment(powers):
        return F(sum(spin_vector(powers)), mass ** (len(powers)+1))

    @cache
    def log_coefficient(powers):
        i = next(i for i, k in enumerate(powers) if k)
        coefficient = powers[i] * moment(powers)
        for part in product(*(range(j+1) for j in powers)):
            if part[i] and part != powers:
                other = tuple(a-b for a, b in zip(powers, part))
                coefficient -= part[i] * log_coefficient(part) * moment(other)
        return coefficient / powers[i]

    for n, m in product(range(flank+1), repeat=2):
        Fnm = dot(f[n], f[m])
        if n and m:
            subtract = S * Fnm + dot(f[n], f[0])*dot(f[0], f[m])
        elif n or m:
            subtract = S * Fnm
        else:
            subtract = S*S/2
        predicted = dot(h[n], h[m]) - subtract
        assert predicted == log_coefficient((1,)*n + (2,) + (1,)*m)
        if n == m == 1:
            print("central and two neighbors", width, height, t, str(predicted))

    # Two actual half-slabs with distinct transverse coupling and depth.
    def boundary(z, depth):
        a, b = z.numerator, z.denominator
        factors = [(b-a)**d * (b+a)**(count-d) for d in range(count+1)]
        v = weights.copy()
        for _ in range(depth):
            v = [w*sum(x*factors[(i^j).bit_count()] for j,x in enumerate(v))
                 for i,w in enumerate(weights)]
        return [F(sum(x*(-1)**((s & p).bit_count()) for s,x in enumerate(v)), sum(v))
                for p in configs]

    L, R = boundary(F(1, 5), 1), boundary(F(2, 7), 2)
    marked = dot([L[q] for q in Q], [R[q] for q in Q]) - sum(L[p]*R[p] for p in P)**2/2
    def row(func):
        return max(sum(func((1 << i) ^ (1 << j)) for j in range(count) if j != i)
                   for i in range(count))
    l, r, q = row(L.__getitem__), row(R.__getitem__), row(lambda p: L[p]*R[p])
    assert abs(marked)/count <= min(l*l*r, r*r*l)/4 + q*q/2
    print("log coefficients passed", (flank+1)**2, "half-slab area bound passed")


if __name__ == "__main__":
    for width, height, t in [(2, 2, F(1, 4)), (3, 2, F(1, 5)), (3, 2, F(1, 3))]:
        raw_spin_test(width, height, t, 2)
