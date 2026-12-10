"""Adjacent squared interface activities in a zero-field Ising tube with three free planes."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
import json
from pathlib import Path


def check(width, height, t):
    area = width * height
    states = range(1 << area)
    edges = [(i, i + 1) for i in range(area) if (i + 1) % width]
    edges += [(i, i + width) for i in range(area - width)]
    n, d = t.numerator, t.denominator
    weights = []
    for s in states:
        broken = sum(((s >> i) ^ (s >> j)) & 1 for i, j in edges)
        weights.append((d - n)**broken * (d + n)**(len(edges) - broken))
    z = sum(weights)
    def sign(s, mask):
        return (-1)**((s & mask).bit_count())
    def mean(vector):
        return sum(w*x for w, x in zip(weights, vector)) / F(z)

    moments = [mean([sign(s, mask) for s in states]) for mask in states]
    def observable(k):
        masks = [p for p in states if p.bit_count() == k]
        return [sum(moments[p]*sign(s, p) for p in masks) for s in states]
    def var(vector):
        avg = mean(vector)
        return mean([(x - avg)**2 for x in vector])
    A, B = observable(2), observable(4)
    a = mean(A)
    var_a = var(A)
    var_response = var([y-a*x for x, y in zip(A, B)])
    predicted = var_response - var_a**2/2

    # Raw spin weights for both vertical interfaces, before taking the logarithm.
    # k selected bonds in an interface between spins at Hamming distance r.
    def elementary(k, r):
        return sum((-1)**i*comb(r, i)*comb(area-r, k-i)
                   for i in range(max(0, k+r-area), min(k, r)+1))
    kernel = [[elementary(2*k, r) for r in range(area+1)] for k in range(3)]
    Z = {}
    for i, j in product(range(3), repeat=2):
        total = 0
        for middle in states:
            left = sum(w*kernel[i][(left_spin^middle).bit_count()]
                       for left_spin, w in zip(states, weights))
            right = sum(w*kernel[j][(right_spin^middle).bit_count()]
                        for right_spin, w in zip(states, weights))
            total += weights[middle] * left * right
        Z[i, j] = F(total, z**3)
    @cache
    def logcoef(i, j):
        p = 0 if i else 1
        m = (i,j)[p]
        current = m * Z[i,j]
        for h, k in product(range(i+1), range(j+1)):
            multiplicity = (h,k)[p]
            if multiplicity and (h,k) != (i,j):
                current -= multiplicity * logcoef(h,k) * Z[i-h,j-k]
        return current / m

    actual = logcoef(2,2)
    assert predicted == actual
    return dict(width=width, height=height, tanhK=str(t), raw_log_22=str(actual),
                variance_A=str(var_a), variance_response=str(var_response), formula=str(predicted))


if __name__ == "__main__":
    cases = [(2,2,F(1,5)), (3,2,F(1,5)), (3,2,F(1,4)), (2,2,F(1,2))]
    result = [check(*case) for case in cases]
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2), encoding="utf-8")
    for row in result:
        print(row["width"], row["height"], row["tanhK"], row["raw_log_22"])

