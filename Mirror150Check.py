"""Integer tests of mixed brackets and first-return truncation across both bases."""
import json
from itertools import product
from math import lcm
from pathlib import Path

import numpy as np

from Mirror149Check import gates, direct, parity


def transfer(n, edges, p, r):
    m = 1 << n
    edges = [(1 << i) | (1 << j) for i, j in edges]
    K, dk = gates(n, edges, p, r)
    T, dt = direct(n, edges, p, r)
    d = lcm(dk, dt**2)
    K *= d // dk
    W = np.kron(T, T) * (d // (dt**2))
    C = np.zeros_like(K)
    for a, g, x in product(range(m), repeat=3):
        C[m*a+g, m*x+(x^g)] = (-1)**parity(a & x)
    assert (C @ C.T == m*np.identity(m*m, dtype=object)).all()
    assert (K @ C == C @ W).all()
    return K, W, C, d, T, dt


def fir(K, gate, R, d):
    # d^R F_R(K/d). Internal indices outside gate are exactly the misses.
    out = np.zeros_like(K)
    v = K.copy()
    for j in range(R):
        out = d*out + gate[:, None] * v * gate[None, :]
        if j+1 < R:
            v = v[:, gate == 0] @ K[gate == 0, :]
    assert (out >= 0).all() and (out == out.T).all()
    return out


def schedule(K, W, C, m, d, gates):
    rows = []
    for mask, r in gates:
        g = np.array([1-parity(mask & (u % m)) for u in range(m*m)], dtype=object)
        w = np.array([1-parity(mask & ((x//m) ^ (x % m))) for x in range(m*m)], dtype=object)
        assert (g[:, None]*C == C*w[None, :]).all()
        K = fir(K, g, r, d)
        W = fir(W, w, r, d)
        d = d**r
        assert (K @ C == C @ W).all()
        rows.append(dict(mask=mask, cutoff=r, denominator_digits=len(str(d)),
                         spin_support=int(np.count_nonzero(W.sum(axis=1))),
                         label_support=int(np.count_nonzero(K.sum(axis=1)))))
    return rows


def brackets(K, C, T, d, dt, m, depth):
    alpha = np.zeros(m*m, dtype=object)
    alpha[0] = 1
    Y = np.identity(m, dtype=object)
    tests = [(1, -1), (2, -1), (3, 1), (4, -1), (1, -1)]
    readings = []
    for a, sign in tests[:depth]:
        alpha = alpha @ K
        Y = (T @ Y @ T) * (d // (dt**2))
        s = np.array([(-1)**parity(a & x) for x in range(m)], dtype=object)
        Y = Y * (s[:, None] + sign*s[None, :])
        alpha = np.array([alpha[u ^ (m*a)] * (1 + sign*s[u % m])
                          for u in range(m*m)], dtype=object)
        assert (alpha >= 0).all()
        assert (alpha @ C == Y.ravel()).all()
        # Close after one transfer, every possible final mark b.
        z = alpha @ K
        X = (T @ Y @ T) * (d // (dt**2))
        values = []
        for b in range(m):
            value = sum(X[x, x] * (-1)**parity(x & b) for x in range(m))
            assert value == m * z[m*b] and value >= 0
            values.append(value)
        readings.append(dict(mark=a, sign=sign, strictly_positive=sum(v>0 for v in values),
                             max_trace_numerator=str(max(values))))
    return readings


def local_feedback(T, m, n, edges, p, r):
    # Spin 0 fixed to + in the rows/columns B. The diagonal d represents
    # exp(-K sum(neighbours)) using rational arithmetic.
    from fractions import Fraction
    q = Fraction(p*p, r*r)
    gamma = q**-2
    adj = [i+j for i, j in edges if min(i, j)==0]
    B = T[::2, ::2]
    C = T[::2, 1::2]
    W = T[1::2, 1::2]
    d = np.array([q**(-sum(1-2*((x >> j)&1) for j in adj))
                  for x in range(0, m, 2)], dtype=object)
    assert (C == gamma * B * d).all()
    assert (W == d[:, None] * B * d).all()
    left, right = C.copy(), B.copy()
    for misses in range(1, 6):
        right = right @ (d[:, None]**2 * B)
        assert (left @ C.T == gamma**2 * right).all()
        left = left @ W
    # Sum the globally reversed pair and retain the even quotient.
    Y = T + T[::-1, :]
    assert (T[::-1, ::-1] == T).all() and (Y[::2, ::2] == Y[::2, ::2].T).all()
    times = 0
    for i in range(1, n):
        E = [u+v-i for u, v in edges if i in (u, v)]
        old = sum(j<i for j in E)
        bound = q**(len(E)+2-2*old)
        for y in range(1 << i, m, 2 << i):
            assert (Y[:, y] <= bound * Y[:, y ^ (1 << i)]).all()
            times += m
    return dict(first_return_misses=[1, 2, 3, 4, 5], anchor_column_entries=times)


def run(name, n, edges, p, r):
    K, W, C, d, T, dt = transfer(n, edges, p, r)
    m = 1 << n
    tests = brackets(K, C, T, d, dt, m, 5)
    chain = schedule(K, W, C, m, d, [(3, 2), (6, 3), (4, 2)])
    return dict(graph=name, transverse_edges=edges, q=f"{p*p}/{r*r}",
                dimension=m*m, one_step_denominator=str(d), nested_brackets=tests,
                local=local_feedback(T, m, n, edges, p, r),
                truncations=chain, full_cross_basis_comparisons=4*m**4)


if __name__ == "__main__":
    data = [run("path", 3, [(0, 1), (1, 2)], 2, 1),
            run("triangle", 3, [(0, 1), (1, 2), (2, 0)], 3, 2)]
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    print([(a["graph"], a["full_cross_basis_comparisons"],
            [v["strictly_positive"] for v in a["nested_brackets"]]) for a in data])
