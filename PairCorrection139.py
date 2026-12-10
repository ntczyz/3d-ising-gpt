"""Check the first correction using the original even-edge partition polynomial."""
from collections import defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
import json


DEGREE = 4
ZERO = (0,) * (DEGREE + 1)
ONE = (1,) + ZERO[1:]


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def mul(a, b):
    return tuple(sum(a[j] * b[i-j] for j in range(i+1)) for i in range(DEGREE+1))


def div_unit(a, b):
    assert b[0] == 1
    q = []
    for i in range(DEGREE + 1):
        q.append(a[i] - sum(q[i-j] * b[j] for j in range(1, i+1)))
    return tuple(q)


def rectangular(width, height):
    return width * height, [
        (i, j) for i in range(width * height)
        for j in ([i + 1] if (i + 1) % width else []) +
                 ([i + width] if i + width < width * height else [])
    ]


def slices(nv, edges):
    boundary = defaultdict(lambda: list(ZERO))
    edge_masks = [(1 << a) | (1 << b) for a, b in edges]
    for degree in range(DEGREE + 1):
        for horizontal in combinations(edge_masks, degree):
            odd = 0
            for e in horizontal:
                odd ^= e
            boundary[odd][degree] += 1
    pairs = [(1 << a) | (1 << b) for a, b in combinations(range(nv), 2)]
    return pairs, dict(boundary)


def mixed_log(nv, edges, seams):
    """Every selected seam has exactly two occupied edges; other seams have zero."""
    pairs, boundary = slices(nv, edges)
    moments = []
    for marks in range(1 << seams):
        current = {0: ONE}
        for j in range(seams):
            allowed = pairs if marks & (1 << j) else [0]
            future = {}
            for target in allowed:
                count = ZERO
                for source, weight in current.items():
                    layer = boundary.get(target ^ source)
                    if layer is not None:
                        count = add(count, mul(weight, layer))
                if count != ZERO:
                    future[target] = count
            current = future
        count = ZERO
        for source, weight in current.items():
            count = add(count, mul(weight, boundary.get(source, ZERO)))
        moments.append(count)
    moments = [div_unit(p, moments[0]) for p in moments]
    # From F * d_j(log F) = d_j F in formal edge weights, squarefree in the seams.
    connected = [ZERO]
    for marks in range(1, 1 << seams):
        distinguished = marks & -marks
        remainder = marks ^ distinguished
        correction = ZERO
        part = remainder
        while part:
            correction = add(correction, mul(moments[part], connected[marks ^ part]))
            part = (part-1) & remainder
        connected.append(tuple(v-w for v, w in zip(moments[marks], correction)))
    return connected[-1]


def count_formula(nv, edges, seams):
    neighbors = [set() for _ in range(nv)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    squares = sum(comb(len(u & v), 2) for u, v in combinations(neighbors, 2)) // 2
    wedges = sum(comb(len(N), 2) for N in neighbors)
    B = wedges + 4*squares
    n = seams-1
    return B + 8*squares + n*(4*B - len(edges) + 12*squares) + 4*comb(n, 2)*B


def main():
    graphs = {f"grid_{w}x{h}": rectangular(w, h)
              for w, h in [(2, 1), (3, 1), (2, 2), (3, 2), (3, 3)]}
    graphs["K2_3"] = 5, [(i, j) for i in (0, 1) for j in (2, 3, 4)]
    graphs["disconnected"] = 6, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5)]
    result = {}
    for name, (nv, edges) in graphs.items():
        result[name] = []
        for seams in range(1, 6):
            jet = mixed_log(nv, edges, seams)
            assert jet == (0, 0, len(edges), 0, count_formula(nv, edges, seams)), (name, seams, jet)
            result[name].append(jet[-1])
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n")
    for name, values in result.items():
        print(name, values)


if __name__ == "__main__":
    main()
