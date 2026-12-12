"""Exact finite-period comparison for arbitrary block resampling.

The common z^M/(5^N 2^|E|)^M cancels when conditioning on a fixed M.
Arrival bit 0 means spin +1. The tests use q=2, t=3/5.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import json


def words(n):
    states = list(range(1 << n))
    table = {(x, y): [()] for x in states for y in states}
    for i in range(n):
        mask = 1 << i
        misses = [x for x in states if x & mask]
        states = [x for x in states if not (x & mask)]
        new = {}
        for x, y in product(states, repeat=2):
            paths = list(table[x, y])
            for z in misses:
                paths.extend(u+(z,)+v for u, v in product(table[x, z], table[z, y]))
            assert len(paths) == len(set(paths))
            new[x, y] = paths
        table = new
    return [w+(0,) for w in table[0, 0]]


def variation(p, r):
    return sum(abs(p[key]-r[key]) for key in p.keys() | r.keys()) / 2


def check(n, edges, k, periods, j, b, shape):
    assert all(j <= i < n and 0 <= t < b for t, i in shape)
    language = words(n)
    grouped = defaultdict(list)
    for parts in product(language, repeat=k):
        x = sum(parts, ())
        if len(x) in periods:
            grouped[len(x)].append(x)

    @lru_cache(maxsize=None)
    def weight(x):
        exp = 0
        for t, y in enumerate(x):
            exp += n-(y ^ x[t-1]).bit_count()
            exp += sum(((y >> i) & 1) == ((y >> l) & 1) for i, l in edges)
        return 4**exp

    data = []
    for m in sorted(grouped):
        valid = set(grouped[m])
        assert len(valid) == len(grouped[m])
        pre, post = Counter(), Counter()
        marginal, changed = Counter(), Counter()
        charged, clear_states = 0, 0
        total = m * sum(map(weight, valid))
        for x in valid:
            wx = weight(x)
            charged += wx * sum((y & ((1 << j)-1)) == 0 for y in x)
            for s in range(m):
                pattern = [((s+d) % m, i) for d, i in shape]
                cells = sorted(set(pattern))
                def read(path):
                    return tuple((path[t] >> i) & 1 for t, i in pattern)
                clear = all(x[(s+d) % m] & ((1 << j)-1) for d in range(b))
                pre[s, x] += wx
                marginal[read(x)] += wx
                resampling = []
                for bits in product((0, 1), repeat=len(cells)):
                    y = list(x)
                    for (t, i), value in zip(cells, bits):
                        y[t] = (y[t] & ~(1 << i)) | (value << i)
                    y = tuple(y)
                    if clear:
                        assert y in valid
                    resampling.append((y, weight(y)))
                clear_states += int(clear)
                den = sum(w for _, w in resampling)
                for y, wy in resampling:
                    weight_y = Q(wx*wy, den)
                    post[s, y] += weight_y
                    changed[read(y)] += weight_y
        assert sum(pre.values()) == sum(post.values()) == total
        assert sum(marginal.values()) == sum(changed.values()) == total
        tv = variation(post, pre)/total
        local = variation(changed, marginal)/total
        bound = Q(b*charged, total)
        assert 0 <= local <= tv <= bound
        data.append(dict(period=m, paths=len(valid), clear_starts=clear_states,
                         prior_support=len(pre), posterior_support=len(post),
                         full_tv=str(tv), marginal_tv=str(local), b_times_prefix=str(bound)))
    return dict(sites=n, edges=edges, word_count=k, prefix=j, b=b, shape=shape, cases=data)


if __name__ == "__main__":
    data = [
        check(2, [(0, 1)], 2, range(2, 9), 1, 2, [(0, 1), (1, 1)]),
        check(3, [(0, 1), (1, 2)], 1, range(1, 6), 2, 1, [(0, 2)]),
        check(3, [(0, 1), (1, 2), (2, 0)], 1, range(1, 5), 1, 2,
              [(0, 1), (0, 2), (1, 2)]),
    ]
    report = dict(q=2, t="3/5", R=2, fixed_length_cases=sum(len(d["cases"]) for d in data),
                  results=data)
    print(report["fixed_length_cases"], "cases")
    for d in data:
        print([(e["period"], e["paths"], round(float(Q(e["full_tv"])), 5),
                round(float(Q(e["b_times_prefix"])), 5)) for e in d["cases"]])
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n",
                                                 encoding="utf8")
