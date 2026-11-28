"""Minimum Frobenius rank at relative error <= 1/10, t=9/41, even sector."""
from math import comb


def required_rank(n):
    layers = [(comb(n, k), 81**k * 1681**(n-k)) for k in range(0, n+1, 2)]
    total = sum(count * weight for count, weight in layers)
    target = (99*total + 99) // 100
    kept = 0
    for count, weight in layers:
        needed = (target + weight-1) // weight
        if needed <= count:
            return kept + needed
        target -= count * weight
        kept += count
    raise AssertionError("full spectrum should suffice")


if __name__ == "__main__":
    for size in (2, 4, 8, 16, 32):
        print(size, required_rank(size*size))
