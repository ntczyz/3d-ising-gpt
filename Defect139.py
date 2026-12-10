"""Direct single-copy logarithm test for the finite-height Newton coefficients.

H is the open three-vertex path.  Every occupied seam contains exactly two
vertices.  Their three possible positions allow genuine single-edge hops.
The code builds the edge-set partition polynomial before taking its logarithm.
"""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import comb


def path_partition(interfaces, max_degree):
    # On a tree there is exactly one horizontal edge set of given even boundary.
    boundary_degrees = {0b000: 0, 0b011: 1, 0b110: 1, 0b101: 2}
    states = {(0, 0, 0): 1}
    for pos in range(interfaces):
        new = defaultdict(int)
        for (previous, seams, h), count in states.items():
            for current in boundary_degrees:
                degree = h + boundary_degrees[previous ^ current]
                if degree <= max_degree:
                    mask = seams | (int(current != 0) << pos)
                    new[current, mask, degree] += count
        states = new
    result = defaultdict(int)
    for (current, seams, h), count in states.items():
        degree = h + boundary_degrees[current]
        if degree <= max_degree and seams:
            result[seams, degree] += count
    return result


def path_log(interfaces, k, excess):
    degree = 2 * k + excess
    terms = path_partition(interfaces, degree)
    full = (1 << interfaces) - 1
    if k not in (1, 2):
        raise ValueError("the test packs one or two copies per seam")

    @cache
    def coeff(factors, twice, once, remaining):
        if factors == 0:
            return int(twice == once == remaining == 0)
        if remaining < 2 * factors or not (twice | once):
            return 0
        # Members of 'twice' have two outstanding seam units; 'once' have one.
        total = 0
        for (mask, h), weight in terms.items():
            if h <= remaining - 2 * (factors - 1) and not mask & ~(twice | once):
                total += weight * coeff(factors - 1, twice & ~mask, once ^ mask,
                                        remaining - h)
        return total

    return sum(Fraction((-1) ** (j - 1), j) *
               coeff(j, full if k == 2 else 0, full if k == 1 else 0, degree)
               for j in range(1, degree // 2 + 1))


def newton_table(values):
    first = []
    while values:
        first.append(values[0])
        values = [right - left for left, right in zip(values, values[1:])]
    return first


if __name__ == "__main__":
    # The one-hop generating function on this path is
    # A = 1 + 2 y cosh(sqrt(2) u).  Thus the top Newton coefficients at excess
    # 2 and 4 for k=2 are -8 and -64, respectively.
    for k, excess, expected_top in [(1, 2, 4), (2, 2, -8), (2, 4, -64)]:
        observed = [path_log(m, k, excess) for m in range(1, excess + 3)]
        newton = newton_table(observed)
        assert newton[excess:] == [expected_top, 0]
        assert all(sum(c * comb(m - 1, j) for j, c in enumerate(newton)
                       if j <= m - 1) == v for m, v in enumerate(observed, 1))
        print(f"k={k} excess={excess} direct={observed} Newton={newton}")
