"""Exact rational-u checks by evaluating scaled transfer coefficients at integers."""
from functools import cache
from math import prod, comb
import numpy as np
from Orders148 import weights, supports


@cache
def types(order):
    return weights(supports(order))


def scaled(order, u, limit):
    """Return L^order [w^order] c_n/u^n, n=0 through limit."""
    assert type(u) is int and abs(u) > 1
    # Largest support order 2k has at most 2k+1 columns.
    maxr = order // 2
    L = prod(1 - u**j for j in range(1, maxr + 1))
    degree = order + 1
    terms = np.arange(degree)
    slots = terms[None, :] - terms[:, None]
    slots[slots < 0] = degree

    def mul(v, s):
        return v @ np.append(s, 0)[slots]

    def inv(s):
        assert s[0] == 1
        y = np.zeros(degree, dtype=object)
        y[0] = 1
        for j in range(1, degree):
            y[j] = -(s[j:0:-1] @ y[:j])
        return y

    def dot(a, b):
        cross = a.T @ b
        return np.array(
            [sum(cross[j, i - j] for j in range(i + 1)) for i in range(degree)], dtype=object
        )

    def compute(sig):
        k, edges = sig
        rows = np.arange(1 << (k - 1))
        shifts = [rows ^ (e >> 1) for e in edges]
        counts = [(i.bit_count() + 1) // 2 for i in range(len(rows))]
        assert max(counts) <= maxr
        v = np.array([u**r for r in counts], dtype=object)
        d = np.array([0] + [u ** (r - 1) for r in counts[1:]], dtype=object)

        def H(x):
            y = x.copy()
            for s in shifts:
                y[:, 1:] += L * y[s, :-1]
            return y

        x = np.zeros((len(rows), degree), dtype=object)
        x[0, 0] = 1
        for r in range(1, degree):
            a = H(x)
            num = v[1:] * a[1:, r] - x[1:, :r] @ a[0, r:0:-1]
            den = 1 - v[1:]
            assert not any(num % den)
            x[1:, r] = num // den
        a = H(x)
        eb = a[rows ^ 1]
        density = inv(dot(x, a))
        g = mul(dot(x, eb), density)
        obs = mul(eb - mul(a, g), density)
        invz = inv(a[0])
        y = mul(a, invz)
        p = x[rows ^ 1] - mul(x, x[1])
        ans = []
        for n in range(limit + 1):
            ans.append(np.sum(obs * p[:, ::-1]))
            b = H(p)
            p = d[:, None] * mul(b - mul(y, b[0]), invz)
        return np.array(ans, dtype=object)

    values = sum(count * compute(sig) for sig, count in types(order).items())
    assert all(type(x) is int for x in values)
    return values


P6 = (
    (-12, -740, -6564, -20252, -28912, -20252, -6564, -740, -12),
    (216, 2260, 5616, 3532, -3972, -5716, -1936, -12, 12),
    (2425, 3732, -2320, -6964, -2942, 3212, 2600, 148, 109),
    (8657, -11060, -12352, 18964, -814, -4460, 3768, -3444, 741),
    (14006, -37128, 7032, 59528, -53276, -7672, 29432, -14728, 2806),
    (10710, -37240, 26040, 48440, -79100, 14840, 37240, -26040, 5110),
    (3164, -12656, 12656, 12656, -31640, 12656, 12656, -12656, 3164),
)
R6 = ((680, 3280, 5280, 3280, 680), (568, 1088, 0, -1088, -568), (168, 0, -336, 0, 168))


def horner(coeff, u):
    value = 0
    for c in reversed(coeff):
        value = u * value + c
    return value


def sixth(u, n):
    regular = sum(comb(n, k) * horner(c, u) for k, c in enumerate(P6))
    tail = sum(n**k * horner(c, u) for k, c in enumerate(R6))
    return (regular + u ** (n + 2) * tail) * (1 - u) ** 2 * (1 - u * u) ** 4 * (1 - u**3) ** 6


def sixth_certificate():
    """The 77 x 21 grid proves all n and u by the bounds in Orders148.md."""
    assert len(types(6)) == 57
    for u in range(2, 79):
        actual = scaled(6, u, 20)
        assert all(z == sixth(u, n) for n, z in enumerate(actual)), u


def eighth_test(u, limit=35):
    """Check the second exponential at one u only, after killing the first two bands."""
    values = scaled(8, u, limit)
    for root, r in [(1, 9), (u, 5)]:
        for _ in range(r):
            values = values[1:] - root * values[:-1]
    # L^8 /(1-u)^8/(1+u)^4
    f = (1 - u * u) ** 4 * (1 - u) ** 4 * (1 - u**3) ** 8 * (1 - u**4) ** 8
    value = (
        144
        * u**4
        * (1 + 4 * u + 10 * u * u + 4 * u**3 + u**4)
        * f
        * (u * u - 1) ** 9
        * (u * u - u) ** 5
    )
    assert all(v == value * u ** (2 * n) for n, v in enumerate(values)), u


if __name__ == "__main__":
    sixth_certificate()
    print("Exact order six, 77 integer arguments and 21 distances.")
    for u in [-3, -2, 2, 3, 4, 5, 7]:
        eighth_test(u, 17 if u != 7 else 35)
        print(f"Order eight residual tested at u={u}.")
