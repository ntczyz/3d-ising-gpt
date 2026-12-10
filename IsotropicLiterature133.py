"""Cross-check the simple-cubic zero-field high-temperature bulk normalization.

AF: Arisue & Fujiwara, arXiv:hep-lat/0209002, Table I.
GE: Guttmann & Enting, arXiv:hep-lat/9212032, equations (16),(17), Table 2.
v=tanh(K), Z_site = 2 cosh(K)^3 exp(F), H=exp(F).
Columns typed from the two different papers; only the overlap is certified here.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product


def transfer_series(order):
    """Independent free-box computation. Coefficients are packed in base 2^(E+1).

    In any partially processed graph, each edge subset contributes once, so
    no coefficient can reach 2^(E+1). Masking discards only orders > order.
    """
    @lru_cache(None)
    def log_box(shape):
        a,b,c = shape
        if a <= 0:
            return [0]*(order+1)
        n = a*b
        edges = [(i, j) for i in range(n) for j in range(i+1,n)
                 if abs(i//b-j//b) + abs(i%b-j%b) == 1]
        bits = 1 + len(edges)*c + n*(c-1)
        digit = (1 << bits)-1
        limit = (1 << ((order+1)*bits))-1
        dim = 1 << (n-1)
        states = [1] + [0]*(dim-1)
        vertical = [bits*(s.bit_count() + s.bit_count()%2) for s in range(dim)]
        for layer in range(c):
            for u,v in edges:
                flip = ((1 << u) ^ (1 << v)) & (dim-1)
                states = [(val + (states[s^flip] << bits)) & limit
                          for s,val in enumerate(states)]
            if layer+1 < c:
                states = [(v << shift) & limit for v,shift in zip(states, vertical)]
        unit = [(states[0] >> (k*bits)) & digit for k in range(order+1)]
        assert unit[0] == 1
        # Store k*[z^k]logD to keep all arithmetic integral.
        deriv = [0]*(order+1)
        for k in range(1,order+1):
            deriv[k] = k*unit[k] - sum(deriv[j]*unit[k-j] for j in range(1,k))
        return deriv

    # Second backward differences in each box coordinate recover the exact
    # bounding-box contribution. A connected even-graph log monomial of
    # order <=N crosses each occupied coordinate cut at least twice, so
    # its three coordinate spans sum to at most N/2.
    total = [0]*(order+1)
    for a in range(1, order//2+2):
        for b in range(1, order//2+3-a):
            for c in range(1, order//2+4-a-b):
                for dx,dy,dz in product(range(3),repeat=3):
                    w = (-2 if dx==1 else 1)*(-2 if dy==1 else 1)*(-2 if dz==1 else 1)
                    coeffs=log_box(tuple(sorted((a-dx,b-dy,c-dz))))
                    for k in range(1,order+1):
                        total[k] += w*coeffs[k]
    return [Fraction(total[k],k) if k else Fraction(0) for k in range(order+1)]


def compare_tables(recompute=16):
    # Index is the power of v^2; H(0)=1, F(0)=0.
    unit = [1, 0, 3, 22, 192, 2046, 24853, 329334, 4649601,
            68884356, 1059830112, 16809862992]
    pressure = list(map(Fraction, ["0", "0", "3", "22", "375/2", "1980",
                                   "24044", "319170", "18059031/4",
                                   "201010408/3", "5162283633/5", "16397040750"]))
    # dH = H dF, so n H_n = sum_{j=1}^n j F_j H_{n-j}.
    for n in range(1, len(unit)):
        check = sum(j*pressure[j]*unit[n-j] for j in range(1,n+1))
        assert check == n*unit[n], (n, check, n*unit[n])
        print(2*n, pressure[n], unit[n])
    if recompute:
        fresh = transfer_series(recompute)
        for k in range(recompute+1):
            expected = pressure[k//2] if k % 2 == 0 else 0
            assert fresh[k] == expected, (k, fresh[k], expected)
        print("Independent open-box transfer + mixed differences through",recompute,"passed.")


if __name__ == "__main__":
    compare_tables()
