"""Direct strip spin sums and exact rational checks for the path section."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import cos, pi, prod, sin, sqrt
from pathlib import Path
import json


def direct_strip(width, seams, t):
    spins = list(product((-1, 1), repeat=width))
    weights = [prod(t.denominator + t.numerator*a*b for a, b in zip(s, s[1:]))
               for s in spins]
    z = sum(weights)
    # Exactly two vertical factors are inserted in every selected seam.
    pair_factor = [[((sum(a*b for a, b in zip(s, r)))**2-width)//2
                    for s in spins] for r in spins]
    moments = []
    for mask in range(1 << seams):
        v = weights.copy()
        for j in range(seams):
            if mask & (1 << j):
                v = [w*sum(x*y for x, y in zip(row, v))
                     for w, row in zip(weights, pair_factor)]
            else:
                total = sum(v)
                v = [w*total for w in weights]
        moments.append(Q(sum(v), z**(seams+1)))
    connected = [Q(0)]
    for mask in range(1, 1 << seams):
        sub = mask ^ (mask & -mask)
        value = moments[mask]
        while sub:
            value -= moments[sub]*connected[mask ^ sub]
            sub = (sub-1) & (mask ^ (mask & -mask))
        connected.append(value)
    return connected[-1]


def wedge_strip(width, seams, t):
    p = list(combinations(range(width), 2))
    cap = [t**(j-i) for i, j in p]
    step = [[t**(abs(i-k)+abs(j-l))-t**(abs(i-l)+abs(j-k)) for k, l in p] for i, j in p]
    v = cap
    for _ in range(seams-1):
        v = [sum(a*b for a, b in zip(row, v)) for row in step]
    return sum(a*b for a, b in zip(cap, v))


def free_walk(width, steps):
    pairs = list(combinations(range(width), 2))
    v = {p: int(p[1] == p[0]+1) for p in pairs}
    for _ in range(steps):
        v = {(i, j): sum(v.get(q, 0) for q in ((i-1, j), (i+1, j), (i, j-1), (i, j+1)))
             for i, j in pairs}
    return sum(v[i, i+1] for i in range(width-1))


def sine_spectrum(width, steps):
    modes = range(1, width+1)
    lam = {r: 2*cos(pi*r/(width+1)) for r in modes}
    end = {r: sqrt(2/(width+1))*sin(pi*r/(width+1)) for r in modes}
    return sum(16*(end[r]*end[s]/(lam[r]-lam[s]))**2*(lam[r]+lam[s])**steps
               for r, s in combinations(modes, 2) if (r+s) % 2)


def series_square(v):
    return [sum(v[i]*v[k-i] for i in range(k+1)) for k in range(len(v))]


def bulk_coefficients(t, order):
    # Expand (a-x-sqrt((a-x)^2-4t^2))/(4t^2) in x; its x^k
    # coefficient is the exact sine-weighted integral of (a-2t cos q)^(-k-1).
    a = 1+t*t
    h = 1-t*t
    root = [h]
    for k in range(1, 2*order):
        rhs = -2*a if k == 1 else int(k == 2)
        root.append((rhs-sum(root[i]*root[k-i] for i in range(1, k)))/(2*h))
    caps = [h**(2*n)*(-int(n==0)-root[2*n+1])/2 for n in range(order)]
    s = [1+2*caps[0]] + [2*x for x in caps[1:]]
    y = series_square(s)
    y2 = series_square(y)
    assert y[0] == (a/h)**2
    for k in range(1, order):
        assert y2[k-1] - y[k] - y[k-1] == 0
    return caps


def main():
    strips = {}
    for t in (Q(1, 5), Q(1, 2)):
        for width in range(2, 6):
            values = []
            for seams in range(1, 6):
                direct = direct_strip(width, seams, t)
                assert direct == wedge_strip(width, seams, t)
                values.append(str(direct))
            strips[f"t={t},width={width}"] = values
    for width in range(2, 11):
        for steps in range(9):
            exact = free_walk(width, steps)
            assert abs(exact-sine_spectrum(width, steps)) < 1e-7
    bulk = {str(t): [str(x) for x in bulk_coefficients(t, 8)] for t in (Q(1, 5), Q(1, 2))}
    report = {"direct_physical_log_seams_1_to_5": strips,
              "sine_walk_checks": "N=2..10, s=0..8; error < 1e-7 versus exact integer",
              "bulk_integral_and_quartic_seams_1_to_8": bulk}
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2) + "\n")
    print("40 exact strip cumulants, 81 walk moments, 16 bulk coefficients verified")


if __name__ == "__main__":
    main()
