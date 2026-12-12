"""Independent finite-step checks for tropical extrema on the infinite square lattice."""
from collections import Counter
from functools import cache
from itertools import combinations
from fractions import Fraction
from pathlib import Path
import json


def level(p):
    x, y = p
    return min(abs(x), abs(x - 1)) + abs(y)


def cone(n):
    return {(x, y) for x in range(-n, n + 2) for y in range(-n, n + 1) if level((x, y)) <= n}


def hood(p):
    x, y = p
    return {(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)}


def bit(p):
    x, y = p
    return 1 << ((x + 4) * 9 + y + 4)


def mask(s):
    return sum(map(bit, s))


def bits(s):
    while s:
        v = s & -s
        yield v
        s ^= v


def subsets(s):
    a = s
    while True:
        yield a
        if a == 0:
            return
        a = (a - 1) & s


root = mask(cone(0))
links = {bit(p): mask(hood(p)) for p in cone(2)}


@cache
def transitions(f):
    # For fixed F', enumerate all subsets of its cut, aggregating parity,
    # touched sites and number of selected edges.
    out = [(0, 0, 0)]
    for u in bits(f):
        for v in bits(links[u] & ~f):
            e = u | v
            out.extend([(p ^ e, a | e, n + 1) for p, a, n in out])
    return out


def first_two():
    # Two full unrestricted steps excluding the last two, sufficient for m=4.
    yield root, 0, root, 0, 0
    for F in subsets(root):
        for x, A, k in transitions(F):
            S = root ^ x
            V = root | A
            yield S, F, V, 1, 2 - k
            for g in subsets(S):
                for y, B, h in transitions(F ^ g):
                    yield S ^ y, F ^ g, V | B, 2, 2 - k + S.bit_count() - h


def last_two(S, dropped, visited, budget):
    # Only cases within one unit of the zero-waste upper bound are needed.
    # An excess edge ending at an already visited inactive spin would leave
    # it dropped, and a double visit to a new spin leaves the latter dropped.
    # Thus neither is possible at budget <= 1, provided old drops are active.
    dp = Counter({(0, 0): 1})
    for u in bits(visited):
        nxt = Counter()
        for a in subsets(links[u] & ~visited):
            odd = a.bit_count() % 2
            drop = u if odd != int(bool(dropped & u)) else 0
            # F' free for occupied vertices with no selected child.
            mult = 1 + int(bool(S & u) and not a)
            for (used, c), n in dp.items():
                if not a & used and (drop | c).bit_count() <= budget:
                    nxt[used | a, c | drop] += n * mult
        dp = nxt
    out = Counter()
    for (new, c), n in dp.items():
        if c.bit_count() == budget:
            out[(visited | new) & ~c] += n
    return +out


def direct():
    # Target scores below are only lower bounds. Verify no greater score,
    # and count every tie (including every last-step flip) by endpoint size.
    lower = [4, 10, 25]
    groups = Counter()
    samples = Counter()
    for S, F, V, r, score in first_two():
        samples[r] += 1
        budget = score + S.bit_count() + V.bit_count() - lower[r]
        if budget < 0:
            continue
        assert budget <= 1
        dropped = V & ~S
        assert dropped & ~F == 0 or budget == 0
        groups[r, S, F & dropped, V, budget] += 1
    answer = {}
    for r in range(3):
        counter = Counter()
        for (k, S, df, V, B), mult in groups.items():
            if k != r:
                continue
            if (V & ~S) != df:
                continue  # Inactive dropout, no budget to restore.
            for b in range(B + 1):
                z = last_two(S, df, V, b)
                if b < B:
                    assert not z
                for endpoint, value in z.items():
                    counter[endpoint] += value * mult * (1 << endpoint.bit_count())
        lead = sum(counter.values())
        counts, norms = Counter(), Counter()
        for endpoint, val in counter.items():
            assert val % (1 << lower[r]) == 0
            counts[endpoint.bit_count()] += val
            norms[endpoint.bit_count()] += (val >> lower[r]) ** 2
        print(r + 2, samples[r], lower[r], lead, lead >> lower[r], counts, norms, flush=True)
        assert lead > 0 and lead % (1 << lower[r]) == 0
        answer[r + 2] = dict(
            prefixes=samples[r],
            degree=lower[r],
            paths=lead,
            leading=lead >> lower[r],
            end_sizes=dict(sorted(counts.items())),
            norm_squares=dict(sorted(norms.items())),
        )
    return answer


def add(*polys):
    return [sum(p[k] for p in polys if k < len(p)) for k in range(max(map(len, polys)))]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def arm(L, extra=False):
    assert L >= 1
    a, b = ([1, 1], [1, 3]) if extra else ([1], [1, 1])
    for _ in range(1, L):
        a, b = b, add(b, [0] + a)
    return b, a


def center(left, right):
    u, v = left
    w, x = right
    return add(mul(u, w), [0] + add(mul(u, x), mul(v, w), mul(v, x)))


def formula(m):
    N = m - 2
    assert N >= 2
    left = center(arm(N, True), arm(N))
    right = center(arm(N - 1), arm(N))
    overlap = mul([0] * (N + 1) + [3, 1], center(arm(N - 1), arm(N - 1)))
    both = mul(left, right)
    assert len(both) == 2 * N + 4 and min(both) > 0
    degree = 2 * sum(j * j for j in range(1, N + 2)) - 2 * N + 1
    square = (N + 1) ** 2
    ends = {2 * square - 2 + 2 * k: v << (square + 1 + k + degree) for k, v in enumerate(both)}
    norms = {
        2 * square - 2 + 2 * k: v << (2 * (square + k))
        for k, v in enumerate(add(both, overlap))
    }
    a, b = 2**N, (-1) ** N
    paths = sum(ends.values())
    lead = paths >> degree
    assert lead * 81 == (140 * a * a + 14 * a * b - 1) * (28 * a * a - 2 * a * b + 1) * (
        1 << (square + 1)
    )
    return dict(degree=degree, paths=paths, leading=lead, end_sizes=ends, norm_squares=norms)


def exterior(L, sign, full):
    # Distinct histories for fixed root, independently of the recurrence.
    choices = []
    for i in range(-L + 1, L):
        if not full and i == sign * (L - 1):
            continue
        ch = {("outer", j) for j in [i - 1, i, i + 1] if abs(j) >= abs(i)}
        if full and i == sign * (L - 1):
            ch.add(("gap", sign))
        pairs = list(combinations(ch, 2))
        choices.append(pairs)
    d = {frozenset()}
    for pairs in choices:
        nxt = set(d)
        for a in d:
            for pair in pairs:
                if a.isdisjoint(pair):
                    z = a.union(pair)
                    assert z not in nxt
                    nxt.add(z)
        d = nxt
    return d


def overlap_test(N):
    a, b = (exterior(N + 1, i, True) for i in (-1, 1))
    p, q = (exterior(N + 1, i, False) for i in (-1, 1))
    top = {frozenset(z - {("gap", -1)}) for z in a if ("gap", -1) in z}
    bot = {frozenset(z - {("gap", 1)}) for z in b if ("gap", 1) in z}
    assert Counter((len(v) + 1) // 2 for v in top & bot) == {N + 1: 3, N + 2: 1}
    assert Counter(len(v) // 2 for v in p & q) == dict(
        enumerate(center(arm(N - 1), arm(N - 1)))
    )
    assert Counter(len(v) // 2 for v in a) == dict(enumerate(center(arm(N, True), arm(N))))
    assert Counter(len(v) // 2 for v in p) == dict(enumerate(center(arm(N - 1), arm(N))))


def position(left, r, y):
    return (abs(y) - r if left else 1 + r - abs(y), y)


def growth(r):
    if r == 1:
        return [((0, 0), [(-1, 0), (0, -1), (0, 1)]), ((1, 0), [(1, 1), (2, 0)])]
    pairs = [((0, 1 - r), [(0, -r), (1, 1 - r)])]
    for left in (True, False):
        for y in range(1 - r, r, 2):
            q = position(left, r - 1, y + int(y < 0))
            pairs.append((q, [position(left, r, y), position(left, r, y + 1)]))
    return pairs


def finite_test(m, k, t):
    # Compute the original trajectory and its squared-activity representation
    # independently for an admissible choice of nontrivial free bits.
    N = m - 2
    a = (1 + t * t) / (2 * t)
    b = (1 - t * t) / (2 * t)
    c = (1 + t * t) / (1 - t * t)
    d = 2 * t / (1 - t * t)
    S = cone(0)
    F = set()
    D = J = edges = 0
    direct = modified = Fraction(1)

    def spin(site, flip):
        return (-1) ** ((sum(site) + int(site in flip)) % 2)

    for r in range(1, m + 1):
        pairs = growth(r) if r <= N else growth(r)[:k] if r == N + 1 else []
        parents = {p for p, _ in pairs}
        A = [(p, q) for p, children in pairs for q in children]
        assert len(parents) == len(pairs) and parents <= S
        free = {(x, y) for x, y in S if (3 * x - 5 * y + 7 * r + k) % 11 < 5}
        F1 = (F - S) | parents | free
        G = F ^ F1
        assert G <= S and F1 <= cone(r - 1)
        assert all(p in F1 and q not in F1 and q in hood(p) for p, q in A)
        bdy = sum(len(hood(p) - F1) for p in F1)
        direct *= a ** (len(S) - len(G)) * b ** len(G) * c ** (bdy - len(A)) * d ** len(A)
        for p in S:
            modified *= 1 + t * t * spin(p, F1) * spin(p, F)
        cell = cone(r - 1)
        for p in cell:
            for q in hood(p):
                if q not in cell or p < q:
                    J += 1
                    modified *= 1 + t * t * spin(p, F1) * spin(q, F1)
        D += len(S) - len(A)
        edges += len(A)
        for p, q in A:
            S.symmetric_difference_update((p, q))
        F = F1
        if r <= N:
            assert S == cone(r) - {(0, 0), (1, -r)}
    V = m * (m + 1) * (2 * m + 1) // 3
    assert D == V - 2 * m * m - 2 * m + 5
    assert J == 2 * V + 2 * m * m + m
    assert len(S) == 2 * (N + 1) ** 2 - 2 + 2 * k == edges + 1
    assert direct == (2 * t) ** (-D) * (1 - t * t) ** (-J) * (1 + t * t) ** (-edges) * modified


if __name__ == "__main__":
    rows = direct()
    assert rows[2]["norm_squares"][6] == rows[3]["norm_squares"][6]
    for k, v in formula(4).items():
        assert rows[4][k] == v, (k, v, rows[4][k])
    for m in range(5, 11):
        rows[m] = formula(m)
        h = 2 * (m - 1) ** 2 - 2
        assert rows[m - 1]["norm_squares"][h] == rows[m]["norm_squares"][h]
    for n in range(2, 10):
        overlap_test(n)
    checks = 0
    for m in range(4, 9):
        for k in range(2 * m):
            for t in (Fraction(1, 3), Fraction(2, 5), Fraction(4, 5)):
                finite_test(m, k, t)
                checks += 1
    print("Exact finite-temperature trajectory comparisons:", checks)
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(rows, indent=2) + "\n", encoding="utf8"
    )
