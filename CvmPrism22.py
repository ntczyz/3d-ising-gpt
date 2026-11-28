"""Independent integer high-temperature enumeration of a periodic square strip."""
from fractions import Fraction as F
from math import sqrt, log1p
from itertools import product


def even_sum(n, t):
    # Faces give independent cycles (one private upper edge per face).
    # The last generator is the lower winding cycle.
    total = 0
    for ring in (0, 1):
        for bits in product(range(2), repeat=n):
            edges = sum(bits) + sum(b ^ ring for b in bits)
            edges += sum(bits[i] ^ bits[i-1] for i in range(n))
            total += t**edges
    return total


def multiply(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def report(n, r):
    t = (r*r-1)/(r*r+1)
    c, d = r**2+r**-2, r**2-r**-2
    a = [[r*c, 2/r], [2*r, c/r]]
    prod = [[1, 0], [0, 1]]
    for _ in range(n):
        prod = multiply(prod, a)
    z = prod[0][0]+prod[1][1]+(r*d)**n+(d/r)**n
    if n <= 12:
        assert z == 2**(2*n)*((r+1/r)/2)**(3*n)*even_sum(n,t)
    main = (float(a[0][0]+a[1][1])+sqrt(float((a[0][0]-a[1][1])**2+16)))/2
    small = float(c*c-4)/main
    ratios = [small/main, float(r*d)/main, float(d/r)/main]
    print(n, "per-site CVM correction", log1p(sum(x**n for x in ratios))/(2*n))


if __name__ == "__main__":
    for length in (4, 8, 12, 24, 48):
        report(length, F(5,4))
