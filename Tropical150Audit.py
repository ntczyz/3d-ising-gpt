"""Direct finite-boundary audit of the lower-size frequency formulas."""
from Tropical150 import *
from Tropical149Next import advance, growth, pairs, position


def shell_counts(N, b=None):
    S = cone(N) - {g(N), L if b is None else b}
    V = (S | {L}) if b is None else S
    potential = cone(N + 1) - V
    labels = {q: 1 << k for k, q in enumerate(sorted(potential))}
    frontier = sorted((p for p in S if hood(p) & potential))
    # State consists of the child bit mask, number of odd parents and
    # count of activated parents. Do not use any matching-polynomial code.
    states = Counter({(0, 0, 0): 1})
    for p in frontier:
        avail = sum(labels[q] for q in hood(p) & potential)
        nxt = Counter()
        for a in subsets(avail):
            par = a.bit_count() % 2
            for (used, odd, k), count in states.items():
                if a & used or odd + par > int(b is None):
                    continue
                nxt[used | a, odd + par, k + int(a != 0)] += count
        states = nxt
    main = Counter()
    extra = Counter()
    last = Counter()
    for (a, odd, k), count in states.items():
        size = a.bit_count() - odd
        wt = Q(2) ** (size - k) * count
        if odd:
            extra[size // 2] += wt
            continue
        main[size // 2] += wt
        if b is not None:
            continue
        sites = S | {p for p, id in labels.items() if id & a}
        assert hood(L) <= sites
        ci = sum(len(hood(p) & sites) for p in sites) // 2
        co = sum(len(hood(p) - sites) for p in sites)
        last[size // 2 - 1] += wt * ci / 2
        last[size // 2] += wt * co / 2
    return main, extra, last


def test(N):
    d = clean_at_three()
    for i in range(3, N):
        nxt = Counter()
        for b, count in d.items():
            for z, n in clean_step(i, b).items():
                nxt[z] += count * n
        d = nxt
    act = terminal(N, d)
    main, odd, last = shell_counts(N)
    mobile = Counter()
    for b, count in d.items():
        for k, v in shell_counts(N, b)[0].items():
            mobile[k] += count * v
    scale = 2 ** ((N + 1) ** 2 + 1)
    for obj, source in [
        (main, "leading"),
        (mobile, "mobile"),
        (odd, "odd_parent"),
        (last, "last_edge"),
    ]:
        assert {
            2 * (N + 1) ** 2 - 2 + 2 * k: v * scale * (1 + (source != "leading"))
            for k, v in obj.items()
            if v
        } == (act[source] if source == "leading" else act["components"][source])
    print("Boundary audit passed", N)


def monotone():
    # Check every reachable early transition. A shell hole dies or has
    # one mandatory continuation. Every viable shell-to-shell change
    # after the continuation obeys the monotonicity constraint.
    states = set(clean_at_three())
    step = cache(clean_step)
    edges = stays = swaps = 0
    for r in range(3, 9):
        nxt = set()
        for b in states:
            a = step(r, b)
            if level(b) == r:
                assert not a or a == {b: 1}
            for z, count in a.items():
                edges += 1
                nxt.add(z)
                if z == b:
                    stays += 1
                elif z == g(r):
                    swaps += 1
                else:
                    assert level(z) == r + 1
                    if step(r + 1, z) and b != g(r - 2):
                        assert abs(z[1]) <= abs(b[1]) + 2
        states = nxt
    print("Transition audit passed", edges, stays, swaps)


def inserted():
    count = 0
    for r in range(6, 29, 2):
        s = r + 1
        for j in range(3, r - 2, 2):
            for k in range(1, j, 2):
                old = position(True, r - 1, -j)
                new = position(True, r + 1, -k)
                slope = position(True, r, -j - 1)
                left = position(True, r, -r)
                groups = (
                    [
                        (slope, [old, position(True, s, -j - 1)]),
                        (left, [g(r), position(True, s, -s)]),
                    ]
                    + pairs(False, s, -r, s)
                    + pairs(True, s, -r, -j - 2)
                    + pairs(True, s, -j, -k - 1)
                    + pairs(True, s, 1 - k, s)
                )
                S = cone(r) - {g(r), old}
                for h, step in ((s, groups), (s + 1, growth(s + 1))):
                    S, f, free, score, edges = advance(S, set(), step)
                    assert S == cone(h) - {new, g(h)} and not f
                    assert len(edges) == 4 * h + 2 and free == 2 * h * h - 2 - (2 * h + 1)
                count += 1
    print("Inserted pairs of steps passed", count)


if __name__ == "__main__":
    test(4)
    monotone()
    inserted()
