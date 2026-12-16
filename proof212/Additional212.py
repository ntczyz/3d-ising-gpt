"""Reproduce the supplementary checks for rounds 209 and 212.

Run with Python 3.9+ and no third-party packages.  The original five finite
graphs are tested by Test212.py before its check function is used on seven
additional graphs. Above order 46 only two formulae are compared.
"""
from collections import Counter
from itertools import permutations, product
from math import comb
from pathlib import Path
import runpy


def finite_graphs():
    original = Path(__file__).with_name("Test212.py")
    check = runpy.run_path(str(original))["check"]
    tri = [(0, 1), (1, 2), (0, 2)]
    other = [(i+3, j+3) for i, j in tri]
    check("disconnected triangles", 6, tri+other)
    check("bridge and leaf", 7, tri+other+[(2, 3), (4, 6)])
    check("mixed degrees", 6, [(0, 1), (0, 2), (2, 3), (1, 3),
                                (0, 4), (1, 4), (1, 5), (2, 5)])
    check("degree six", 7, [(0, j) for j in range(1, 7)]+[(1, 2), (3, 4), (5, 6)])
    check("square with diagonal and leaf", 5,
          [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 4)])
    for length in (3, 4):
        edges = [(i, i+1) for i in range(length-1)] + [(0, length-1), (0, length)]
        check(f"cycle {length} and leaf", length+1, edges)
        # Exactly one cycle. The sole remaining vertex had degree 1.
        # Rebuilding the induced graph changes its diagonal from 1 to
        # 1-w^2. The correction uses -2*w^length times this minor.
        retained, recomputed = (1, 0, 0), (1, 0, -1)
        delta = {length+i: 2*(x-y) % 4 for i, (x, y) in
                 enumerate(zip(retained, recomputed)) if 2*(x-y) % 4}
        assert delta == {length+2: 2}
        print("wrong degree convention changes the answer at w^", length+2)


def square_lattice_symbol():
    # Aizenman and Warzel, arXiv:1709.06052, (A.3).
    # Store exp(i*pi/4) as u, with u^4 = -1. None denotes a zero entry.
    phase = [[0, None, -1, 1], [None, 0, 1, -1],
             [1, -1, 0, None], [-1, 1, None, 0]]
    dirs = [(-1, 0), (1, 0), (0, 1), (0, -1)]
    out = Counter()
    for p in permutations(range(4)):
        sign = (-1)**sum(i < j and p[i] > p[j] for i in range(4) for j in range(4))
        for b in product([0, 1], repeat=4):
            if any((not v and p[i] != i) or (v and phase[i][p[i]] is None)
                   for i, v in enumerate(b)):
                continue
            h = sum(phase[i][p[i]] for i, v in enumerate(b) if v)
            x, y = (sum(dirs[p[i]][k] for i, v in enumerate(b) if v) for k in range(2))
            out[sum(b), x, y, h % 4] += sign*(-1)**((sum(b)+h//4) % 2)
    want = {(0, 0, 0, 0): 1, (2, 0, 0, 0): 2, (4, 0, 0, 0): 1}
    for x, y in dirs:
        want[1, x, y, 0] = -1
        want[3, x, y, 0] = 1
    assert {k: v for k, v in out.items() if v} == want
    print("square lattice determinant (A.3) OK, 11 monomials")


def block(n, p):
    # [z^n] v^p for v=z^2/(1-z^2).
    return 0 if n % 2 or n < 2*p else comb(n//2-1, p-1)


def ray(n, p):
    total = 0
    while 2*p <= n:
        total += block(n, p)
        p *= 2
    return total


def local(n):
    # Round 209, (1).  This returns z F'(z) modulo 16.
    return 4*(ray(n, 2) + ray(n, 3) + 2*(ray(n, 7) + block(n, 2) + block(n, 3)))


def compare():
    N = 1024
    modulus = 4*N
    central = [comb(2*j, j) for j in range(N+1)]
    # Round 212, (2), using the integer kernel in round 211.
    lifted = [(3*(-1)**(n+1) + 4*(n % 4 == 2)) % modulus for n in range(N+1)]
    for k in range(1, N+1):
        c, total = 1, 0
        for j in range(k+1):
            total = (total+(c % modulus)**2*central[j]) % modulus
            c = c*(k-j)//(j+1)
        half = central[k]//2*total % modulus
        u, v = 0, 1
        for n in range(k, N+1):
            lifted[n] = (lifted[n]-half*(-1)**(n-k)*(u+v)) % modulus
            u, v = v, v*(n+1+k)//(n+1-k)
    print("index, round 212 modulus, round 212 prediction")
    for n in range(1, N+1):
        m = 4*(n & -n)
        assert (lifted[n]-local(n)) % min(m, 16) == 0, n
        if n >= 16 and n & (n-1) == 0:
            print(n, m, lifted[n] % m)
    print("209 and 212 agree on all shared bits through order", N)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks")
    finite_graphs()
    square_lattice_symbol()
    compare()
