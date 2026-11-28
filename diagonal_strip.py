"""Exact diagonal-plane kernel for an infinite strip of cross section 2 by 2.

At exp(2K)=2 the matrix uses integer weights. Divide by exp(K*bonds)
per two planes to restore the physical normalization.
"""
from itertools import product
from math import prod
from sympy import Matrix, Symbol, factor_list


def diagonal_kernel(side):
    sites = list(product(range(side), repeat=2))
    index = {xy: i for i, xy in enumerate(sites)}
    stars = []
    for x, y in sites:
        lower = [(x, y), (x-1, y), (x, y-1)]
        upper = [(x, y), (x+1, y), (x, y+1)]
        stars.append(([index[p] for p in lower if p in index],
                      [index[p] for p in upper if p in index]))

    def entry(u, v):
        factors = []
        for lower, upper in stars:
            up = sum((u >> i) & 1 for i in lower) + sum((v >> i) & 1 for i in upper)
            degree = len(lower) + len(upper)
            factors.append(2**up + 2**(degree-up))
        return prod(factors)

    n = 2**len(sites)
    return Matrix(n, n, entry), sum(len(lo)+len(hi) for lo, hi in stars)


if __name__ == "__main__":
    kernel, bonds = diagonal_kernel(2)
    x = Symbol("x")
    # Rational integer coefficients, exact factorization.
    polynomials = factor_list(kernel.charpoly(x).as_expr())[1]
    print("Bonds per two planes:", bonds)
    for polynomial, multiplicity in polynomials:
        print(polynomial, "multiplicity", multiplicity)
