"""Exact integer partition sum at exp(2K)=2, free boundaries."""
from math import log, cosh


def weighted_sum(a, b, h):
    """Return sum over configurations of 2**(number of aligned bonds)."""
    n = a * b
    edges = [(i, i + 1) for i in range(n) if i % a + 1 < a]
    edges += [(i, i + a) for i in range(n - a)]
    aligned = [
        sum(((s >> i) ^ (s >> j)) & 1 == 0 for i, j in edges)
        for s in range(1 << n)
    ]
    weights = [1 << power for power in aligned]
    for _ in range(h - 1):
        # Vertical weights factor as a tensor product of [[2,1],[1,2]].
        for bit in range(n):
            step = 1 << bit
            for start in range(0, len(weights), 2 * step):
                for i in range(start, start + step):
                    x, y = weights[i], weights[i + step]
                    weights[i], weights[i + step] = 2*x + y, x + 2*y
        weights = [value << power for value, power in zip(weights, aligned)]
    return sum(weights)


if __name__ == "__main__":
    spectrum = [2,0,0,16,30,48,64,48,30,16,0,0,2]
    assert weighted_sum(2, 2, 2) == sum(g << (12-k) for k, g in enumerate(spectrum))
    a, b, h = 4, 4, 16
    total = weighted_sum(a, b, h)
    volume = a*b*h
    seams = 1/a + 1/b + 1/h
    bonds = 3*volume - (b*h + a*h + a*b)
    k = log(2)/2
    pressure = (log(total) - bonds*k)/volume
    print("integer weighted sum =", total)
    sublattice_lower = 3*k + log(1 + 2**(-6))/2
    print("bulk interval endpoints (rounded):", max(sublattice_lower, pressure + seams*log(cosh(k))), pressure + seams*k)

