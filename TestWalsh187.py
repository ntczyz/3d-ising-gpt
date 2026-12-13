"""Round 187. Independent endpoint masks, odd join and support-line tests.
Python 3.10+. Pure integers. Uses no stored spectra or earlier scripts.
"""
from collections import Counter
from itertools import combinations, product


def val(m):
    if m < 4:
        return (0, 2, 4, 10)[m]
    return m*(m+1)*(2*m+1)//3 - 2*m*m - 2*m + 5


def bounds(m):
    if m == 2:
        return 2, 6
    if m == 3:
        return 6, 14
    return 2*(m-1)**2-2, 2*m*m-2


def halo(x, y):
    return {(x-1, y), (x+1, y), (x, y-1), (x, y+1)}


def disk(n):
    return {(x, y) for x in range(-n, n+2) for y in range(-n, n+1)
            if min(abs(x), abs(x-1)) + abs(y) <= n}


def prefixes(m):
    roots = disk(0)
    if m == 2:
        yield roots, roots
    elif m == 3:
        for left, right in product(combinations(halo(0, 0)-roots, 2),
                                   combinations(halo(1, 0)-roots, 2)):
            v = roots | set(left) | set(right)
            yield v, v
    else:
        n = m-2
        for dropped, sign in product(range(2), (-1, 1)):
            v = disk(n) - {(1-dropped, sign*n)}
            yield v - {(dropped, 0)}, v


def walsh(m):
    # Do not identify reflection-related configurations. Aggregate by
    # absolute masks, before projecting to the endpoint size.
    index = {p: 1 << i for i, p in enumerate(sorted(disk(m-1)))}
    result = Counter()
    occurrences = Counter()
    h0, h1 = bounds(m)
    for occupied, visited in prefixes(m):
        assert len(occupied) == h0
        ans = {0}
        for p in sorted(occupied):
            exits = halo(*p) - visited
            assert len(exits) <= 3
            choices = [index[u] | index[v] for u, v in combinations(exits, 2)]
            if not choices:
                continue
            out = ans.copy()
            for prev in ans:
                for chosen in choices:
                    if prev & chosen == 0:
                        assert prev | chosen not in out
                        out.add(prev | chosen)
            ans = out
        core = sum(index[u] for u in occupied)
        for added in ans:
            bits = core | added
            h = bits.bit_count()
            assert h0 <= h <= h1 and h % 2 == 0
            sgn = -1 if m >= 4 else 1
            result[bits] += sgn * (1 << (h//2 - int(m < 4)))
            occurrences[bits] += 1
    bands = Counter()
    for mask, amplitude in result.items():
        bands[mask.bit_count()] += amplitude**2
    assert max(occurrences.values()) <= 2
    if m in (2, 3):
        counts = Counter((mask.bit_count(), n) for mask, n in occurrences.items())
        if m == 2:
            assert counts == {(2, 1): 1, (4, 1): 6, (6, 1): 9}
        else:
            assert counts == {(6, 1): 9, (8, 1): 76, (10, 1): 214, (12, 1): 204,
                              (14, 1): 63, (14, 2): 1}
    return bands, Counter(occurrences.values())


def plus(*ps):
    return [sum(row[i] for row in ps if i < len(row))
            for i in range(max(len(row) for row in ps))]


def mul(x, y):
    out = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i+j] += a*b
    return out


def bands_formula(m):
    if m == 2:
        return {2: 1, 4: 24, 6: 144}
    if m == 3:
        return {6: 144, 8: 4864, 10: 54784, 12: 208896, 14: 274432}
    n = m-2
    ordinary, gap = [[1], [1, 1]], [[1, 1], [1, 3]]
    for seq in [ordinary, gap]:
        while len(seq) <= n:
            seq.append(plus(seq[-1], [0]+seq[-2]))

    def tri(a, i, j):
        return plus(mul(a[i], ordinary[j]), [0]+plus(
            mul(a[i-1], ordinary[j]), mul(a[i], ordinary[j-1]),
            mul(a[i-1], ordinary[j-1])))

    diagonal = mul(tri(gap, n, n), tri(ordinary, n-1, n))
    overlap = mul([0]*(n+1)+[3, 1], tri(ordinary, n-1, n-1))
    coeff = plus(diagonal, overlap)
    return {2*(m-1)**2-2+2*k: c << (2*((m-1)**2+k))
            for k, c in enumerate(coeff)}


def run():
    for m in range(2, 7):
        bands, occurrences = walsh(m)
        assert bands == bands_formula(m)
        print(f"m={m}: unique={occurrences[1]} doubled={occurrences[2]} "
              f"B_even={sum(bands.values())}")
    lines = {}
    for m in range(2, 41):
        bands = bands_formula(m)
        assert all(a > 0 for a in bands.values())
        for h, value in bands.items():
            entry = (2*m*h-2*val(m), value)
            assert lines.setdefault(h, entry) == entry
    assert sorted(lines) == list(range(2, 2*40**2, 2))
    for j in range(81):
        pole = max(j*h-cost for h, (cost, _) in lines.items())
        amp = sum(w for h, (cost, w) in lines.items() if j*h-cost == pole)
        if j < 8:
            assert (pole, amp) == [
                (0,1), (2,1), (4,1), (6,1), (8,169),
                (14,144), (20,543120), (34,536576)][j]
        else:
            m = j//2
            assert pole == val(m)+val(j-m)
            assert amp == (1 << (2*m*m) if j%2 else sum(bands_formula(m).values()))
        if j <= 12:
            print(f"j={j} P={pole} B={amp}")
    print("support lines, shared endpoints and parity checked through j=80")


if __name__ == "__main__":
    run()
