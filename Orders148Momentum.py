"""Translated parallel top bond at P=(pi,2*pi/3), including all terms to t^4.

Our x coordinate is along the measured e2-bond, y is along e1.
The phase stored here is twice the real Fourier factor.
"""
from collections import Counter
from itertools import combinations
from Orders148 import base, edge, D, transverse_transfer


def topSupports():
    """Mark one bond on an odd closed walk in the quotient by the bottom roots."""
    front = {(base[0], ())}
    out = set()
    for n in range(6):
        if n % 2:
            for p, s in front:
                if p == base[0]:
                    for i, e in enumerate(s):
                        if e[0][1] == e[1][1]:
                            out.add((e, tuple(sorted(set(s[:i] + s[i + 1 :])))))
        if n == 5:
            break
        nxt = set()
        for p, s in front:
            for x, y in base if p == base[0] else [p]:
                for dx, dy in D:
                    u = x + dx, y + dy
                    nxt.add((base[0] if u in base else u, tuple(sorted(s + (edge(u, (x, y)),)))))
        front = nxt
    return out


def getSigs():
    c = Counter()
    for e, s in topSupports():
        (x, y) = e[0]
        phase = (2 if x % 3 == 0 else -1) * (1 if y % 2 == 0 else -1)
        for j in range(len(s) + 1):
            for sub in combinations(s, j):
                used = set(base)
                old = 0
                while old != len(used):
                    old = len(used)
                    for p, q in sub:
                        if p in used or q in used:
                            used.update((p, q))
                # A top endpoint outside the bottom components gives zero mean
                # by spin flip, or independence when both endpoints are outside.
                if not set(e) <= used:
                    continue
                pos = {v: 1 << i for i, v in enumerate(base + tuple(sorted(used - set(base))))}
                sig = (len(used), tuple(sorted(pos[p] ^ pos[q] for p, q in sub if p in used)))
                c[(sig, pos[e[0]] ^ pos[e[1]])] += (-1) ** (len(s) - j) * phase
    return {s: v for s, v in c.items() if v}


if __name__ == "__main__":
    counts = getSigs()
    terms, compute = transverse_transfer(4, 6)
    vals = sum(c * compute(sig, top) for (sig, top), c in counts.items())
    for i, (j, h) in enumerate(terms):
        print(j, h, list(vals[:, i]))
    print("Multiply by 1/8 for the response normalized by 1/4.")
