"""Exact open-square-grid vacuum eigenvalue jets over QQ(q), graded by both edge directions."""
from collections import Counter
from functools import cache
from sympy import QQ, factor
from sympy.polys.fields import field


K, q = field("q", QQ)


@cache
def log_coefficient(width, height, a, b):
    if width == 0 or height == 0:
        return K.zero
    edges = []
    for j in range(height):
        for i in range(width):
            site = i + width * j
            if i + 1 < width:
                edges.append((1, 0, (1 << site) ^ (1 << (site + 1))))
            if j + 1 < height:
                edges.append((0, 1, (1 << site) ^ (1 << (site + width))))
    subsets = Counter({(0, 0, 0): 1})
    for da, db, ports in edges:
        extra = Counter()
        for (x, y, state), count in subsets.items():
            if x + da <= a and y + db <= b:
                extra[x + da, y + db, state ^ ports] += count
        subsets.update(extra)
    del subsets[0, 0, 0]
    states = [s for s in range(1 << (width * height)) if s.bit_count() % 2 == 0]
    vacuum = {0: K.one}
    vectors = {(0, 0): vacuum}
    eigenvalue = {(0, 0): K.one}
    logarithm = {}
    for degree in range(1, a + b + 1):
        for x in range(max(0, degree - b), min(a, degree) + 1):
            y = degree - x
            transitions = Counter()
            for (dx, dy, ports), count in subsets.items():
                if dx <= x and dy <= y:
                    for s, value in vectors[x - dx, y - dy].items():
                        transitions[s ^ ports] += count * value
            lam = transitions[0]
            eigenvalue[x, y] = lam
            previous = [(dx, dy, coefficient) for (dx, dy), coefficient in eigenvalue.items()
                        if coefficient and 0 < dx + dy < degree and dx <= x and dy <= y]
            v = {}
            for s in states[1:]:
                weight = q ** (s.bit_count() // 2)
                rhs = weight * transitions[s] - sum(c * vectors[x-dx, y-dy].get(s, 0)
                                                    for dx, dy, c in previous)
                if rhs:
                    v[s] = rhs / (1 - weight)
            vectors[x, y] = v
            # Homogeneous Euler derivative: (x*d_x+y*d_y)lambda = lambda*E(log lambda).
            logarithm[x, y] = (degree * lam - sum(
                c * (degree-dx-dy) * logarithm[x-dx, y-dy] for dx,dy,c in previous
            )) * K.one / degree
    return logarithm[a, b]


def bulk(j, k):
    return sum((-1)**(dx+dy) * log_coefficient(j+1-dx, k+1-dy, 2*j, 2*k)
               for dx in range(2) for dy in range(2))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", type=int, choices=(1,2,3,4), default=3)
    n = parser.parse_args().order
    total = K.zero
    for j in range(n // 2 + 1):
        k = n-j
        result = bulk(j, k)
        total += (1 if j == k else 2)*result
        print((j, k), factor(result.as_expr()))
    print(f"T{n} =", factor(total.as_expr()))
    if n in (3,4):
        power, expected = {3:(1,1), 4:(3,17)}[n]
        normalized = (1-q**2)**power*total
        assert normalized.denom(-1) != 0
        assert normalized.numer(-1) == expected * normalized.denom(-1)
