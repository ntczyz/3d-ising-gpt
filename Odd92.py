"""Compare odd-period Fourier multiplicity with direct even bipartite rank."""
from itertools import product
from Gauss92 import basis, cubic


def odd_nullity(m):
    sites = list(product(range(m), repeat=3))
    index = {v: i for i, v in enumerate(sites)}
    rows = []
    for v in sites:
        row = 0
        for axis, direction in product(range(3), (-1, 1)):
            u = list(v)
            u[axis] = (u[axis] + direction) % m
            row ^= 1 << index[tuple(u)]
        rows.append(row)
    return m**3 - len(basis(rows))


if __name__ == "__main__":
    for L in (4, 6, 8, 10, 12, 14, 16, 18, 20, 24):
        q = L & -L
        M = odd_nullity(L // q)
        direct = L**3 - 2 * len(basis(cubic((L, L, L))[-1]))
        assert direct == q*q*(M+1)
        print(L, M, direct, flush=True)
