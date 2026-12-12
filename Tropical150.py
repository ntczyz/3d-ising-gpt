"""Distance-resolved terminal spin counts at the first subleading Laurent power.

All integer recursions use real square-lattice nearest neighbors.
The normalized paths are exact Fractions relative to one leading baseline.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from pathlib import Path
import json
from Tropical149 import (
    level,
    cone,
    hood,
    root as initial,
    subsets,
    transitions,
    bit,
    mask,
    bits,
    arm,
    center,
    mul,
)

L = (0, 0)
R = (1, 0)


def g(n):
    return 1, -n


def pair_graph(occupied, targets, forbid=frozenset()):
    out = Counter()
    for p in occupied - forbid:
        choices = hood(p) & targets
        assert len(choices) <= 3
        for x, y in combinations(sorted(choices), 2):
            out[x, y] += 1
    return out


def solvers(occupied, targets, forbid=frozenset()):
    graph = pair_graph(occupied, targets, forbid)
    nbr = {p: {} for p in targets}
    for (x, y), n in graph.items():
        nbr[x][y] = n
        nbr[y][x] = n

    # Handle low degree first. A triangle consists of the three possible
    # pairs from a parent with three available children.
    def pick(A):
        return min(A, key=lambda p: (len(nbr[p].keys() & A), p))

    @cache
    def match(A):
        if not A:
            return (1,)
        x = pick(A)
        ans = list(match(A - {x}))
        for y, num in nbr[x].items():
            if y not in A:
                continue
            sub = match(A - {x, y})
            if len(ans) <= len(sub):
                ans.extend([0] * (len(sub) + 1 - len(ans)))
            for k, w in enumerate(sub):
                ans[k + 1] += w * num
        return tuple(ans)

    @cache
    def full(A):
        if not A:
            return 1
        x = pick(A)
        return sum(w * full(A - {x, y}) for y, w in nbr[x].items() if y in A)

    return match, full


def two_step_prefix():
    # Directly enumerate all first two selections on the actual lattice.
    sites = {bit(p): p for p in cone(2)}

    def view(s):
        return frozenset(sites[i] for i in bits(s))

    empty = mask(cone(2))
    counts = Counter()
    for F in subsets(initial):
        for x, A, k in transitions(F):
            S = initial ^ x
            V = initial | A
            if S.bit_count() != 6:
                continue
            for flip in subsets(S):
                for y, B, h in transitions(F ^ flip):
                    T = S ^ y
                    if T.bit_count() != 16:
                        continue
                    U = V | B
                    w = 2 + k + h - U.bit_count()
                    if w > 2:
                        continue
                    counts[
                        w,
                        view(empty & ~U),
                        view((U & ~T) & (F ^ flip)),
                        view((U & ~T) & ~(F ^ flip)),
                    ] += 1
    return counts


def canonical(U, s):
    forms = []
    for left in (False, True):
        for sy in (1, -1):
            W = frozenset((1 - x if left else x, sy * y) for x, y in U)
            if g(s) in W:
                forms.append(next(iter(W - {g(s)})))
    assert forms, (U, s)
    return min(forms)


def clean_step(r, b):
    # After all waste is spent, exactly two never-visited sites remain.
    old = cone(r) - {b, g(r)}
    choices = frozenset(cone(r + 1) - old)
    _, full = solvers(old, choices)
    result = Counter()
    for u in choices - {g(r + 1)}:
        ways = full(choices - {g(r + 1), u})
        if ways:
            result[u] += ways
    return result


def clean_at_three():
    counts = two_step_prefix()
    result = Counter()
    seen = Counter()
    for (w, holes, active, inactive), num in counts.items():
        if w < 2:
            assert len(holes) == 1
            x, y = next(iter(holes))
            assert x in (0, 1) and abs(y) == 2
            if not w:
                assert active == {(1 - x, 0)} and not inactive
            else:
                assert inactive == {(x, 0)} and not active
            seen[w] += num
        elif inactive or active:
            # No further excess. A former active drop has no unvisited
            # neighbor to restore it. Inactive drops cannot emit.
            assert all(hood(p) <= cone(2) - holes for p in active)
        else:
            assert holes.isdisjoint(cone(1))
            b = canonical(holes, 2)
            for z, n in clean_step(2, b).items():
                result[z] += Q(num * n, 8)
    assert seen == {0: 8, 1: 4}
    # All other entries into the clean channel require the two old edges
    # L--q and q--y. They are either both in step 3 or split over 2,3.
    V = cone(2) - {g(2)}
    T = frozenset(cone(3) - V)
    for q in hood(L):
        for y in (hood(q) & V) - {L}:
            _, full = solvers(V, T, {q, y, L})
            for b in T - {g(3)}:
                for j in (1, 3):
                    for sub in combinations(hood(y) & (T - {b, g(3)}), j):
                        rest = T - {b, g(3)} - set(sub)
                        ways = full(rest)
                        if ways:
                            ratio = Q(2) ** (7 - 2 - len(rest) // 2)
                            result[b] += ratio * ways * (1 + int(q == R))
    assert all(level(b) >= 2 for b in result)
    return result


def add_scaled(out, poly, factor, delta=0):
    for k, w in enumerate(poly):
        out[k + delta] += factor * w * (1 << k)


def terminal(N, clean):
    v = cone(N) - {g(N)}
    S = v - {L}
    h0 = len(S)
    choices = frozenset(cone(N + 1) - v)
    match, _ = solvers(v, choices)
    M = match(choices)
    baseline = Counter()
    add_scaled(baseline, M, 1)
    assert list(M) == mul(center(arm(N, True), arm(N)), center(arm(N - 1), arm(N)))
    # One last edge. Internal edges lower the endpoint size by 2.
    # For each occupied pair, compute joint occupancy by deleting vertices.
    incidence = Counter()
    inside = sum(len(hood(p) & S) for p in S) // 2
    add_scaled(incidence, M, inside)
    for u in choices:
        k = len(hood(u) & S)
        add_scaled(incidence, M, k)
        add_scaled(incidence, match(choices - {u}), -k)
        for z in hood(u) & choices:
            if z <= u:
                continue
            add_scaled(incidence, M, 1)
            add_scaled(incidence, match(choices - {u}), -1)
            add_scaled(incidence, match(choices - {z}), -1)
            add_scaled(incidence, match(choices - {u, z}), 1)
    out = Counter()
    for k, n in baseline.items():
        out[k - 1] += Q(incidence[k], 2)
        out[k] += 2 * (h0 + 2 * k) * n - incidence[k]
    # One odd parent in the penultimate step, leaving a second active drop.
    odd = Counter()
    for p in S:
        avail = hood(p) & choices
        if not avail:
            continue
        work, _ = solvers(v, choices, {p})
        for j in (1, 3):
            for a in combinations(avail, j):
                add_scaled(odd, work(choices - set(a)), Q(2) ** (j - 2), (j - 1) // 2)
    # One old edge restores the active drop and freezes its neighbor.
    swapped = Counter({k: Q(4 * N - 3, 2) * n for k, n in baseline.items()})
    # Two old edges restore the root and leave a clean double hole.
    mobile = Counter()
    for b, n in clean.items():
        assert level(b) >= 2
        occupied = cone(N) - {b, g(N)}
        candidates = frozenset(cone(N + 1) - occupied)
        z, _ = solvers(occupied, candidates)
        add_scaled(mobile, z(candidates), n)
    parts = {"last_edge": out, "odd_parent": odd, "swap": swapped, "mobile": mobile}
    factor = 2 ** ((N + 1) ** 2 + 1)

    def resolve(seq, weight):
        return {
            h0 + 2 * k: q.numerator
            for k, v in sorted(seq.items())
            if v and (q := Q(v * weight)).denominator == 1
        }

    assert all(
        Q(2 * factor * n).denominator == 1 for part in parts.values() for n in part.values()
    )
    first = Counter()
    for z in parts.values():
        first.update(z)
    return dict(
        leading=resolve(baseline, factor),
        linear=resolve(first, 2 * factor),
        components={k: resolve(v, 2 * factor) for k, v in parts.items()},
        ratio=str(Q(2 * sum(first.values()), sum(baseline.values()))),
        clean_prefix_states=len(clean),
        clean_prefix_mass=str(sum(clean.values())),
    )


def table(maxN):
    data = {}
    d = clean_at_three()
    print("r=3 clean", d)
    for N in range(4, maxN + 1):
        nxt = Counter()
        for b, count in d.items():
            for z, n in clean_step(N - 1, b).items():
                nxt[z] += n * count
        d = nxt
        data[N + 2] = terminal(N, d)
        row = data[N + 2]
        if N > 4:
            prev = data[N + 1]
            h = min(row["leading"])
            assert prev["leading"][h] == row["leading"][h]
            assert prev["linear"][h] == row["linear"][h] - row["components"]["last_edge"][h]
        print("m", N + 2, "mass", row["clean_prefix_mass"], "ratio", row["ratio"], flush=True)
    return data


if __name__ == "__main__":
    data = table(10)
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(data, indent=2) + "\n", encoding="utf8"
    )
