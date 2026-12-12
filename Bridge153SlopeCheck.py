"""Two-sided exact test of the response, independent of numerical differentiation."""
import json
from fractions import Fraction as F
from math import comb
from pathlib import Path
import numpy as np
from Bridge153Check import transfer, triangle, eliminate


def doubled(T, f, y, m, w, R, t):
    # The leading extra bit is never gated. Upstairs-right equals the derivative.
    zero = T * 0
    V = np.block([[T, T * f], [zero, T]])
    result = eliminate(triangle(y * V, t, m, R), w, R)
    assert result.shape == (2, 2) and result[1, 0] == 0 and result[0, 0] == result[1, 1]
    return result[0, 0], result[0, 1]


def interpolated(M, f, y, sequence, R):
    # Degree at most R^sites, recover both coefficients from the original matrix.
    degree = R ** len(sequence)
    value = eliminate(y * M, sequence, R)[0, 0]
    derivative = F(0)
    for k in range(1, degree + 1):
        at_k = eliminate(y * (M * (1 + k * f)), sequence, R)[0, 0]
        derivative += F((-1) ** (k+1) * comb(degree, k), k) * (at_k - value)
    return value, derivative


def path_charge(M, f, y, sequence, R):
    # Unfold the grammar into lists including their final spin, without matrices.
    old = {a: [(b,) for b in range(len(M))] for a in range(len(M))}
    for i in sequence:
        new = {a: [] for a in old if not (a >> i & 1)}
        for start, paths in new.items():
            frontier = [(start, ())]
            for _ in range(R):
                more = []
                for last, prefix in frontier:
                    for block in old[last]:
                        path = prefix + block
                        if path[-1] in new:
                            paths.append(path)
                        else:
                            more.append((path[-1], path))
                frontier = more
            assert len(paths) == len(set(paths))
        old = new
    assert list(old) == [0]
    slope = total = F(0)
    for path in old[0]:
        assert path[-1] == 0 and 0 not in path[:-1]
        factor, charge = F(1), F(0)
        for a, b in zip((0,) + path, path):
            factor *= y * M[a, b]
            charge += f[a, b]
        total += factor
        slope += factor * charge
    return (total, slope), len(old[0])


def check(m, n, R, r, y, unfold):
    q = r**2
    t = (q*q-1)/(q*q+1)
    G = [(a, a+1) for a in range(n-1)]
    T = transfer(n, G, r, t)
    M = transfer(m+n, G, r, t)
    w = list(reversed(range(n)))
    sequence = list(range(n, n+m)) + w
    spins = range(1 << n)
    f = np.array([[F((2*a - 3*b + a*b+1) % 9 - 4, 4) for b in spins]
                  for a in spins], dtype=object)
    tests = [f, 1 + 0*f, f - f.T]
    slopes = []
    count = None
    for obs in tests:
        embedded = np.tile(obs, (1 << m, 1 << m))
        prefix = doubled(T, obs, y, m, w, R, t)
        spin = interpolated(M, embedded, y, sequence, R)
        assert prefix == spin
        if unfold:
            charge, count = path_charge(M, embedded, y, sequence, R)
            assert charge == spin
        slopes.append(spin[1])
    assert slopes[1] > 0 and slopes[2] == 0 and abs(slopes[0]) <= slopes[1]
    return dict(m=m, n=n, R=R, t=str(t), q=str(q), y=str(y),
                degree_bound=R ** (n+m), word_count=count,
                derivative_ratio=str(slopes[0] / slopes[1]), reversed_difference=str(slopes[2]))


def main():
    cases = [check(m, n, R, F(4, 3), F(3, 5), expand)
             for m, n, R, expand in [(0,2,2,True),(1,1,2,True),(1,1,3,True),(1,2,2,True),
                                      (2,1,2,True),(2,2,2,False),(1,2,3,False),(3,1,2,False)]]
    result = dict(arithmetic="fractions.Fraction", cases=cases, slope_pairs=3*len(cases),
                  word_comparisons=sum(3 for c in cases if c["word_count"] is not None))
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["slope_pairs"], result["word_comparisons"])


if __name__ == "__main__":
    main()
