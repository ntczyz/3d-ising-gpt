"""Exact cross-checks for the matrix word formula and the isolated-spin table."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import numpy as np


def transfer(sites, edges, r, t):
    states = range(1 << sites)
    diag = [r ** sum(1 if (s >> i ^ s >> j) & 1 == 0 else -1
                     for i, j in edges) for s in states]
    same, flip = (1 + t) / 2, (1 - t) / 2
    return np.array([[diag[a] * diag[b] * same ** (sites - k) * flip ** k
                      for b in states for k in [(a ^ b).bit_count()]]
                     for a in states], dtype=object)


def eliminate(X, sequence, R):
    # Retain only the zero bit at every gate. Restrict the state index too.
    indices = list(range(len(X)))
    for i in sequence:
        P = [a for a, s in enumerate(indices) if not (s >> i & 1)]
        Q = [a for a, s in enumerate(indices) if s >> i & 1]
        A, B = X[np.ix_(P, P)], X[np.ix_(P, Q)]
        C, D = X[np.ix_(Q, P)], X[np.ix_(Q, Q)]
        X = A if R else A * 0
        for _ in range(1, R):
            X = X + B @ C
            C = D @ C
        indices = [indices[a] for a in P]
    return X


def by_length(B, sequence, R):
    # Independent criterion on actual spin walks. For the new cut, count the
    # previous cut's returns between consecutive new hits, including the endpoint.
    sums = {}
    counts = {}
    for L in range(1, R ** len(sequence) + 1):
        for middle in product(range(1, len(B)), repeat=L-1):
            path = (0,) + middle + (0,)
            clocks = path
            for i in sequence:
                hits = [a for a, s in enumerate(clocks) if not (s >> i & 1)]
                if max(b-a for a, b in zip(hits, hits[1:])) > R:
                    break
                clocks = [clocks[a] for a in hits]
            else:
                weight = F(1)
                for a, b in zip(path, path[1:]):
                    weight *= B[a, b]
                sums[L] = sums.get(L, F(0)) + weight
                counts[L] = counts.get(L, 0) + 1
    return sums, counts


def triangle(X, t, m, R):
    row = [t ** a * X for a in range(m + 1)]
    while len(row) > 1:
        new = []
        for a, b in zip(row, row[1:]):
            H, L = F(1, 2) * (a + b), F(1, 2) * (a - b)
            Y = H if R else H * 0
            if R == 2:
                Y = Y + L @ L
            elif R > 2:
                V = L
                for _ in range(1, R):
                    Y = Y + L @ V
                    V = H @ V
            new.append(Y)
        row = new
    return row[0]


def case(m, E, n, G, R, r, z, evaluate_words=True):
    q = r * r
    t = (q * q - 1) / (q * q + 1)
    u = list(reversed(range(m)))
    w = list(range(n))
    B = transfer(m, E, r, t)
    T = transfer(n, G, r, t)
    joined = transfer(m+n, [(n+i, n+j) for i, j in E]+G, r, t)
    assert np.array_equal(joined, np.kron(B, T))
    head = [i+n for i in u]
    direct = eliminate(z * joined, head, R)
    aux = eliminate(z * B, u, R)[0, 0]
    out = eliminate(direct, w, R)[0, 0]
    checks = ["union", "direct_prefix"]
    counts = None
    if evaluate_words:
        weights, counts = by_length(B, u, R)
        assert sum(v * z ** L for L, v in weights.items()) == aux
        series = 0 * T
        power = np.eye(len(T), dtype=object)
        for L in range(1, max(weights, default=0) + 1):
            power = power @ T
            series = series + (weights.get(L, 0) * z ** L) * power
        assert np.array_equal(direct, series)
        assert eliminate(series, w, R)[0, 0] == out
        checks.extend(["word_weight", "all_word_entries", "word_suffix"])
    if not E:
        tri = triangle(z * T, t, m, R)
        assert np.array_equal(tri, direct)
        assert triangle(np.array([[z]], dtype=object), t, m, R)[0, 0] == aux
        assert eliminate(tri, w, R)[0, 0] == out
        checks.extend(["matrix_triangle", "scalar_triangle", "triangle_suffix"])
    assert len(checks) > 2
    signature = "|".join(str(v) for v in [*direct.flat, aux, out])
    return dict(m=m, E=E, n=n, G=G, R=R, q=str(q), t=str(t), z=str(z),
                prefix_shape=direct.shape, checks=checks,
                word_count_by_length=counts, full_sha256=sha256(signature.encode()).hexdigest())


def main():
    edge = [(0, 1)]
    tests = [case(2, E, 2, edge, R, r, z) for E in [[], edge]
             for R in range(4) for r, z in [(F(3, 2), F(4, 5)), (F(5, 4), F(7, 6))]]
    tests.extend([case(0, [], 2, edge, 2, F(3, 2), F(5, 6)),
                  case(2, [], 0, [], 2, F(3, 2), F(4, 7)),
                  case(3, [], 2, edge, 2, F(4, 3), F(6, 5), False),
                  case(4, [], 2, edge, 2, F(3, 2), F(5, 7), False),
                  case(3, [], 2, edge, 3, F(5, 4), F(2, 3), False)])
    report = dict(arithmetic="fractions.Fraction", cases=tests,
                  case_count=len(tests), passed_checks=sum(len(c["checks"]) for c in tests))
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(report["case_count"], report["passed_checks"])


if __name__ == "__main__":
    main()
