"""Exact structural optimization of Gray bit order. No spin or branch enumeration."""
from functools import cache
from itertools import product
import json
from pathlib import Path


def initial(shape):
    bits = tuple(axis+str(k) for axis, length in zip("xyz", shape)
                 for k in range((length-1).bit_length()))
    edges = set()
    numbers = {}
    for x in product(*map(range, shape)):
        u = sum((((a ^ (a >> 1)) >> k) & 1) << i
                for i, (a, k) in enumerate((a, k) for a, length in zip(x, shape)
                                           for k in range((length-1).bit_length())))
        numbers[x] = u
        for j, a in enumerate(x):
            if a:
                v = numbers[x[:j] + (a-1,) + x[j+1:]]
                edges.add((min(u,v), max(u,v)))
    return bits, frozenset(edges), frozenset()


def free(state):
    bits, edges, fields = state
    n = 1 << len(bits)
    if len(fields) == n:
        return 0
    parent = list(range(n+1))
    for i in fields:
        parent[i] = n

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    components = n-len(fields)
    for i,j in edges:
        a,b = root(i), root(j)
        if a != b:
            parent[a] = b
            components -= 1
    return components


def step(state, h):
    bits, edges, fields = state
    bit = 1 << h
    n = 1 << (len(bits)-1)
    proj = [(u & (bit-1)) | ((u >> (h+1)) << h) for u in range(2*n)]
    seam = set()
    e = [set(), set()]
    f = [set(), set()]
    for i,j in edges:
        u,v = proj[i], proj[j]
        if u == v:
            seam.add(u)
        else:
            e[int(bool(i & bit))].add((u,v))
    for i in fields:
        f[int(bool(i & bit))].add(proj[i])
    child = (bits[:h]+bits[h+1:], frozenset(e[0] & e[1]), frozenset(seam | (f[0] & f[1])))
    j = len(e[0] | e[1]) + len(f[0] | f[1])
    return child, j


def profile(state, order):
    rows = []
    total = 0
    c = free(state)
    for b in order:
        state, j = step(state, state[0].index(b))
        d = free(state)
        n = 1 << len(state[0])
        exponent = j-n+c-d
        total += exponent
        rows.append(dict(bit=b, n=n, j=j, free=d, exponent=exponent, cumulative=total))
        c = d
    return rows


def optimize(shape):
    start = initial(shape)

    @cache
    def dp(state):
        c = free(state)
        if not state[0]:
            return c, [(0, 1, ())]*2
        candidates = [[], []]
        for h, bit in enumerate(state[0]):
            child, j = step(state, h)
            d, tails = dp(child)
            exponent = j - (1 << len(child[0])) + c - d
            assert exponent >= 0
            for dest, (cost, count, order) in zip(candidates, tails):
                dest.append((cost+exponent, count, (bit,)+order))
        extrema = []
        for choices, opt in zip(candidates, (min,max)):
            cost = opt(item[0] for item in choices)
            count = sum(k for v,k,_ in choices if v == cost)
            order = min(order for v,_,order in choices if v == cost)
            extrema.append((cost, count, order))
        return c, extrema

    c, result = dp(start)
    size = dp.cache_info().currsize
    dp.cache_clear()
    out = dict(shape=shape, states=size, initial_free=c)
    for key,(cost,count,order) in zip(('min','max'),result):
        rows = profile(start,order)
        assert rows[-1]['cumulative'] == cost
        out[key] = dict(log2_leaves=cost, orders=count, example=rows)
        print(shape, key, size, cost, count, ' '.join(order), [r['exponent'] for r in rows], flush=True)
    return out


def crosscheck():
    tests = json.loads(Path(__file__).with_name('TestPos162.json').read_text(encoding='utf8'))
    count = 0
    for test in tests:
        start = initial(test['shape'])
        for order in test['orders']:
            rows = profile(start,order.split())
            assert [2**r['cumulative'] for r in rows] == [s['kept'] for s in test['levels']]
            count += 1
    return count


if __name__ == '__main__':
    results = dict(verified=crosscheck(), cubes=[optimize((l,)*3) for l in (2,4,8,16)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
