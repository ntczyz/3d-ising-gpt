"""Independent finite-spin expansion of the multivariate log partition function."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod


def check(t, depth=8):
    configs = list(product((-1, 1), repeat=4))
    edges = ((0, 1), (1, 2), (2, 3), (3, 0))
    pairs = tuple(combinations(range(4), 2))
    weights = [prod(t.denominator + t.numerator * s[i] * s[j] for i, j in edges)
               for s in configs]
    norm = sum(weights)
    seam = [[sum(s[i]*s[j]*r[i]*r[j] for i, j in pairs) for r in configs]
            for s in configs]
    raw = [Fraction(1)]
    ends = weights
    for length in range(1, depth + 1):
        ends = [weights[j]*sum(v*seam[i][j] for i, v in enumerate(ends))
                for j in range(len(configs))]
        raw.append(Fraction(sum(ends), norm**(length+1)))

    # Omitting a seam splits the physical stack into independent components.
    @cache
    def moment(mask):
        if not mask:
            return Fraction(1)
        while mask % 2 == 0:
            mask >>= 1
        n = 0
        while mask % 2 == 1:
            n += 1
            mask >>= 1
        return raw[n] * moment(mask)

    # Cumulant inversion with one marked cut, over *all* subsets.
    @cache
    def connected(mask):
        first = mask & -mask
        result = moment(mask)
        subset = (mask-1) & mask
        while subset:
            if subset & first:
                result -= connected(subset)*moment(mask ^ subset)
            subset = (subset-1) & mask
        return result

    b = 2*t*t/(1+t**4)
    tr = 2*(1-b)*(1+2*b)
    det = (1-b)**2
    trace_prev, trace_curr = Fraction(2), tr
    for length in range(1, depth + 1):
        value = connected((1 << length)-1)
        assert (1-b)*value == b*trace_curr
        trace_prev, trace_curr = trace_curr, tr*trace_curr-det*trace_prev
        if length <= 2:
            print(f"t={t}  cuts={length}  log coefficient={value}")
    print(f"t={t}  checked all {depth} lengths from physical spin sums")


if __name__ == "__main__":
    for temperature in (Fraction(-1, 3), Fraction(1, 3), Fraction(1, 2)):
        check(temperature)
