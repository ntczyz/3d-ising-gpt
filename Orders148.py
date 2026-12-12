"""Fixed transverse bond in the cubic Ising model, exact through relative order eight.

See Orders148.md for projected-support completeness and the degree bound in n.
All polynomial entries are ordinary arbitrary-precision Python integers.
"""
from pathlib import Path
from math import comb
import json
import numpy as np
from LocalBond147 import edge, base, D
from collections import Counter
from itertools import combinations, permutations
from functools import lru_cache


def supports(depth):
    """Eulerian edge supports with the two measurement columns identified."""
    front = {(base[0], frozenset())}
    out = set()
    for n in range(depth + 1):
        if n % 2 == 0:
            out.update(s for p, s in front if p == base[0])
        if n == depth:
            break
        nxt = set()
        for p, s in front:
            for x, y in base if p == base[0] else [p]:
                for dx, dy in D:
                    u = x + dx, y + dy
                    nxt.add((base[0] if u in base else u, s | {edge(u, (x, y))}))
        front = nxt
    return out


@lru_cache(None)
def relevant(sub):
    """Components meeting neither marked column cancel from the ratio."""
    used = set(base)
    old = 0
    while old != len(used):
        old = len(used)
        for p, q in sub:
            if p in used or q in used:
                used.update((p, q))
    return tuple(e for e in sub if e[0] in used)


@lru_cache(None)
def labels(sub):
    """Enumerate breadth-first labels, allowing the two roots to swap."""
    used = set(base) | {x for e in sub for x in e}
    dirs = {u: {v for e in sub if u in e for v in e if u != v} for u in used}
    order = [base[0], base[1]]

    def ordered_keys():
        if len(order) == len(used):
            pos = {u: 1 << i for i, u in enumerate(order)}
            yield tuple(sorted(pos[p] ^ pos[q] for p, q in sub))
        else:
            for x in order:
                add = dirs[x] - set(order)
                if add:
                    for perm in permutations(add):
                        order.extend(perm)
                        yield from ordered_keys()
                        del order[-len(perm) :]
                    break

    key = min(ordered_keys())
    order.reverse()
    return len(used), min(key, min(ordered_keys()))


def weights(all_supports):
    """Möbius inversion on supports, then sum by rooted graph type."""
    c = Counter()
    for s in all_supports:
        for j in range(len(s) + 1):
            for sub in combinations(sorted(s), j):
                c[relevant(sub)] += (-1) ** (len(s) - j)
    signatures = Counter()
    for sub, v in c.items():
        if v:
            signatures[labels(sub)] += v
    return {key: v for key, v in signatures.items() if v}


def transverse_transfer(order, limit, caph=None):
    # Coefficients of u^j w^h with 2*j+h<=order, u=v^2
    terms = [
        (j, h)
        for j in range(order // 2 + 1)
        for h in range(min(caph or order, order - 2 * j) + 1)
    ]
    size = len(terms)
    product = np.array(
        [
            [terms.index((a - j, b - h)) if a >= j and b >= h else size for a, b in terms]
            for j, h in terms
        ]
    )

    def mul(vec, scalar):
        # Zero sentinel for negative indices.
        return vec @ np.append(scalar, 0)[product]

    def invert(scalar):
        assert scalar[0] == 1
        inv = np.zeros(size, dtype=object)
        inv[0] = 1
        table = np.append(scalar, 0)[product]
        for i in range(1, size):
            inv[i] = -(inv[:i] @ table[:i, i])
        return inv

    def dot(x, y):
        # Sum of products of coefficients over all spin subsets.
        cross = x.T @ y
        return np.array(
            [sum(cross[i, k] for i, k in enumerate(col) if k < size) for col in product.T],
            dtype=object,
        )

    def compute(sig, top=3):
        k, edges = sig
        # Even masks represented by mask >> 1. Bit 0 fixed by parity.
        rows = np.arange(1 << (k - 1))
        shift = [rows ^ (e >> 1) for e in edges]
        high = product[terms.index((0, 1))] != size

        def H(x):
            y = x.copy()
            for s in shift:
                y[:, high] += y[s][:, product[1, high]]
            return y

        def scale(j):
            out = []
            for i in range(len(rows)):
                weight = (i.bit_count() + 1) // 2 - j
                out.append(
                    product[terms.index((weight, 0))]
                    if 0 <= weight <= order // 2
                    else np.full(size, size)
                )
            return np.array(out)

        pre, post = scale(0), scale(1)

        def diag(x, idx):
            return np.take_along_axis(
                np.hstack([x, np.zeros((len(rows), 1), dtype=object)]), idx, axis=1
            )

        x = np.zeros((len(rows), size), dtype=object)
        x[0, 0] = 1
        for _ in range(order // 2 + 1):
            a = H(x)
            inv = invert(a[0])
            y = mul(a, inv)
            nx = diag(y, pre)
            if np.array_equal(nx, x):
                break
            x = nx
        else:
            raise ArithmeticError("vacuum not fixed")
        density = invert(dot(x, a))
        eb = a[rows ^ 1]
        e2 = a[rows ^ (top >> 1)]
        g = mul(dot(x, e2), density)
        observe = mul(e2 - mul(a, g), density)
        p = diag(mul(eb - mul(y, eb[0]), inv), post)
        initial = mul(dot(x, eb[rows ^ (top >> 1)]), density) - mul(g, mul(dot(x, eb), density))
        vals = [initial]
        for n in range(1, limit + 1):
            vals.append(dot(observe, p))
            b = H(p)
            p = diag(mul(b - mul(y, b[0]), inv), post)
        return np.array(vals, dtype=object)

    return terms, compute


def run(order=8, limit=13):
    assert order == 8 and limit >= order + 1
    terms, compute = transverse_transfer(order, limit)
    support = supports(order)
    counts = weights(support)
    vals = sum(count * compute(sig) for sig, count in counts.items())
    assert all(type(x) is int for x in vals.flat)
    assert (len(support), len(counts)) == (2418, 259)
    result = {}
    for i, (j, h) in enumerate(terms):
        v = list(vals[:, i])
        if not any(v):
            continue
        assert h % 2 == 0
        # The polynomial tail starts at n=j+1 at the latest.
        diff = v[j + 1 :]
        a = []
        for k in range(h + 1):
            a.append(diff[0])
            diff = [y - x for x, y in zip(diff, diff[1:])]
        assert not any(diff), (j, h, diff)
        # Shift the Newton basis from n-j-1 back to n.
        for _ in range(j + 1):
            a = [sum((-1) ** (k - l) * a[k] for k in range(l, h + 1)) for l in range(h + 1)]
        exceptions = [
            (n, x - sum(c * comb(n, k) for k, c in enumerate(a)))
            for n, x in enumerate(v)
            if x != sum(c * comb(n, k) for k, c in enumerate(a))
        ]
        print((j, h), v[:6], a, exceptions, flush=True)
        result[f"u^{j} w^{h}"] = dict(seq=v, binomial=a, exceptions=exceptions)
    isotropic = {
        k: list(sum(vals[:, i] for i, (j, h) in enumerate(terms) if 2 * j + h == k))
        for k in range(0, order + 1, 2)
    }
    for n in range(1, limit + 1):
        assert isotropic[0][n] == 1
        assert isotropic[2][n] == (n + 1) * (3 * n - 1)
        assert isotropic[4][n] == -8 + 40 * comb(n + 1, 2) + 126 * comb(n + 1, 3) + 112 * comb(
            n + 1, 4
        )
    polynomials = {
        6: [-96, 408, 2733, 8797, 14006, 10710, 3164],
        8: [-1256, 5040, 43080, 212904, 611030, 1025290, 993138, 514998, 110904],
    }
    for k, p in polynomials.items():
        for n, val in enumerate(isotropic[k]):
            assert val == sum(x * comb(n, r) for r, x in enumerate(p)) + 24 * (n == 0 and k == 8)
    print(isotropic)
    return dict(
        order=order,
        supports=len(support),
        types=len(counts),
        anisotropic=result,
        isotropic=isotropic,
        isotropic_binomial_n_ge_1=polynomials,
    )


if __name__ == "__main__":
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(run(), indent=2) + "\n", encoding="utf8"
    )
