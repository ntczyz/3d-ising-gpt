"""Exact free-box checks. Keep both edge directions as distinct slots."""
from collections import Counter, defaultdict
from itertools import permutations, product
import json
from pathlib import Path

ONE = (1, 0)
ZERO = (0, 0)


def multiply(x, y):
    a, b = x
    c, d = y
    return a*c + b*d, a*d + b*c


def split(x, y):
    a, b = x
    c, d = y
    return (a*c, b*d), (b*c, a*d)


def fold(n, edges, unary, counts, merge=False):
    if n == 1:
        return 2 * unary[0][0]
    if merge:
        weights = {}
        for (i, j), pair in edges.items():
            k = (min(i, j), max(i, j))
            weights[k] = multiply(weights.get(k, ONE), pair)
        edges = weights
    # Project away the low bit. Each oriented edge has at most two lifts.
    m = n // 2
    seam = [ONE] * m
    lifts = defaultdict(lambda: [ONE, ONE])
    for (i, j), pair in edges.items():
        u, v = i >> 1, j >> 1
        if u == v:
            seam[u] = multiply(seam[u], pair)
        else:
            lifts[u, v][i & 1] = pair
    sites = [[multiply(pair, seam[i]) for pair in split(*unary[2*i:2*i+2])]
             for i in range(m)]
    choices = [[(key, pair, ((1 << key[0]) ^ (1 << key[1])) if s else 0)
                for s, pair in enumerate(split(*sides)) if pair != ZERO]
               for key, sides in lifts.items()]
    total = 0
    for selection in product(*choices):
        odd = 0
        for _, _, incidence in selection:
            odd ^= incidence
        # The only viable unary choice is the boundary of selected edges.
        fields = [site[(odd >> i) & 1] for i, site in enumerate(sites)]
        if ZERO in fields:
            continue
        counts[n] += 1
        child = {key: pair for key, pair, _ in selection}
        total += fold(m, child, fields, counts, merge)
    return total << m


def check(shape, merge=False):
    points = list(product(*map(range, shape)))
    bonds = [(i, j) for i, x in enumerate(points) for j, y in enumerate(points)
             if i < j and sum(abs(a-b) for a, b in zip(x, y)) == 1]
    # Independent direct sum via histogram of disagreeing physical bonds.
    hist = Counter(sum(((s >> i) ^ (s >> j)) & 1 for i, j in bonds)
                   for s in range(1 << len(points)))
    bits = [(axis, k) for axis, size in enumerate(shape)
            for k in reversed(range((size - 1).bit_length()))]
    n = 1 << len(bits)
    pad = n - len(points)
    out = dict(shape=shape, bonds=len(bonds), padding=pad, tests=[])
    for q, p in [(1, 0), (3, 1), (5, -2)]:
        direct = sum(c * (q-p)**k * (q+p)**(len(bonds)-k) for k, c in hist.items())
        groups = defaultdict(list)
        for order in permutations(bits):
            codes = [sum((((x[a] ^ (x[a] >> 1)) >> k) & 1) << h
                         for h, (a, k) in enumerate(order)) for x in points]
            edges = {(codes[i], codes[j]): (q, p) for i, j in bonds}
            assert len(set(codes)) == len(points)
            assert all((u ^ v).bit_count() == 1 for u, v in edges)
            counts = Counter()
            value = fold(n, edges, [ONE]*n, counts, merge)
            if value != direct << pad:
                raise ValueError((shape, order, q, p, value, direct))
            profile = tuple(counts[n >> i] for i in range(len(bits)))
            groups[profile].append(' '.join('xyz'[a]+str(k) for a, k in order))
        out['tests'].append(dict(q=q, p=p, direct=direct, folded=value,
                                 profiles=[dict(children=c, orders=o)
                                           for c, o in sorted(groups.items())]))
    return out


if __name__ == '__main__':
    rows = [check(box) for box in [(2, 2, 2), (3, 2, 2), (2, 2, 4)]]
    Path(__file__).with_suffix('.json').write_text(
        json.dumps(rows, indent=2) + '\n', encoding='utf-8')
    for row in rows:
        for test in row['tests']:
            print(row['shape'], test['p'], test['direct'],
                  [(x['children'], len(x['orders']), x['orders'][0])
                   for x in test['profiles']])
