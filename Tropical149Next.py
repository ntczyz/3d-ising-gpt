"""Local edge-by-edge verification of the first subleading returning paths.

For every forced bit mask this verifies the transition for *all* free F.
Only the frozen subset F minus S is needed by the next step.
"""

from fractions import Fraction
from math import factorial
from pathlib import Path
import json

from Tropical149 import cone, growth, hood, position

root = (0, 0)


def tip(r):
    return 1, -r


def pairs(left, s, a, b):
    assert (b - a + 1) % 2 == 0 and -s <= a <= b + 1 <= s + 1
    return [
        (
            position(left, s - 1, y + int(y < 0)),
            [position(left, s, y), position(left, s, y + 1)],
        )
        for y in range(a, b, 2)
    ]


def first_three():
    return [
        (root, [(-1, 0)]),
        ((-2, 0), [(-1, 0), (-3, 0), (-2, -1), (-2, 1)]),
        ((0, -2), [(0, -3), (-1, -2)]),
        ((0, 2), [(0, 3), (-1, 2)]),
        ((2, -1), [(2, -2), (3, -1)]),
        ((3, 0), [(4, 0), (3, 1)]),
        ((1, 2), [(1, 3), (2, 2)]),
    ]


def advance(S, frozen, groups):
    # Orient every edge from a forced 1 to a forced 0.
    forced = {p for p, _ in groups}
    zero = {q for _, qs in groups for q in qs}
    assert len(forced) == len(groups) and forced.isdisjoint(zero)
    assert forced - S <= frozen and frozen.isdisjoint(zero) and S.isdisjoint(frozen)
    edges = frozenset((p, q) for p, qs in groups for q in qs)
    assert len(edges) == sum(len(qs) for _, qs in groups)
    free = S - (forced | zero)
    after = S.copy()
    for p, q in edges:
        assert q in hood(p)
        after.symmetric_difference_update((p, q))
    # Every free choice disappears from the frozen subset.
    assert free <= after
    newfrozen = (frozen | forced) - after
    return after, newfrozen, len(free), len(S) - len(edges), edges


def block(r, j, e):
    assert r >= 3 and r % 2 and 1 <= j <= r and j % 2 and e in (0, 1)
    b = position(True, r + 2, -j)
    yield growth(r + 1), {tip(r - 1), tip(r + 1)}
    s = r + 2
    yield (
        [(tip(r), [tip(r - 1), tip(r + 1)])]
        + pairs(False, s, 1 - s, s)
        + pairs(True, s, -s, -j - 1)
        + pairs(True, s, -j + 1, s)
    ), {tip(s), b}
    yield growth(r + 3), {tip(r + 3), b}
    s = r + 4
    z = -j - 2 * e
    yield (
        [(position(True, s - 1, -j - e), [b, position(True, s, z)])]
        + pairs(False, s, 1 - s, s)
        + pairs(True, s, -s, z - 1)
        + pairs(True, s, z + 1, s)
    ), {tip(s - 1), tip(s)}


def start():
    S = cone(0)
    f = set()
    result = []
    for s, groups in enumerate([growth(1), growth(2), first_three()], 1):
        S, f, free, score, edges = advance(S, f, groups)
        assert free == [0, 1, 9][s - 1]
        assert score == [2 - 5, 6 - 10, 16 - 15][s - 1]
        assert S == cone(s) - ({root, tip(s)} if s < 3 else {tip(2), tip(3)})
        assert f == ({root} if s < 3 else set())
        result.append(dict(s=s, free=free, score=score, forced_edges=len(edges)))
    return result


def check_routes(r):
    signatures = set()
    for j in range(1, r + 1, 2):
        for e in (0, 1):
            S = cone(r) - {tip(r - 1), tip(r)}
            f = set()
            trace = []
            for s, (groups, holes) in enumerate(block(r, j, e), r + 1):
                S, f, free, score, edges = advance(S, f, groups)
                assert S == cone(s) - holes and not f
                assert free == 2 * s * s - 2 - (2 * s + 1) and len(edges) == 4 * s + 2
                trace.append(frozenset((min(p, q), max(p, q)) for p, q in edges))
            assert tuple(trace) not in signatures
            signatures.add(tuple(trace))
    assert len(signatures) == r + 1
    # Short tail after the final completed block.
    S = cone(r) - {tip(r - 1), tip(r)}
    for s in range(r + 1, r + 4):
        S, f, free, score, edges = advance(S, set(), growth(s))
        assert not f and S == cone(s) - {tip(r - 1), tip(s)}
        assert free == 2 * s * s - 2 - (2 * s + 1)
    return len(signatures)


def counts(m):
    N = m - 2
    ell = (N - 3) // 4
    a, b = 2**N, (-1) ** N
    E = (140 * a * a + 14 * a * b - 1) * (28 * a * a - 2 * a * b + 1) // 81
    free = sum(2 * s * s - 2 - (2 * s + 1) for s in range(2, N + 1)) + 2 * (
        2 * (N + 1) ** 2 - 2
    )
    D = m * (m + 1) * (2 * m + 1) // 3 - 2 * m * m - 2 * m + 5
    assert free == D + (N + 1) ** 2 - 1
    routes = 4**ell * factorial(ell)
    ratio = Fraction(routes, 2 * E)
    return dict(
        steps=m,
        D=D,
        cycles=ell,
        free_bits=free,
        selected_histories=routes,
        leading_matchings=E,
        relative_linear_lower=str(ratio),
    )


if __name__ == "__main__":
    records = {r: check_routes(r) for r in range(3, 36, 2)}
    result = dict(
        seed=start(),
        branches=records,
        examples=[counts(m) for m in (5, 9, 13, 17, 21, 37, 101)],
    )
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf8"
    )
    print(result["seed"])
    print("Distinct four-step routes checked:", sum(records.values()))
