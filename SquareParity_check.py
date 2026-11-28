"""GF(2) checks of plaquette-span ranks on finite periodic cubic lattices."""
from itertools import combinations, product
from math import cosh, log, log1p, tanh


def plaquette(side, site, a, b):
    def edge(x, axis):
        return 3*((x[0]*side + x[1])*side + x[2]) + axis

    def move(axis):
        return tuple((value + (i == axis)) % side for i, value in enumerate(site))

    return sum(1 << e for e in (edge(site, a), edge(site, b),
                                edge(move(a), b), edge(move(b), a)))


def independent(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def check(side):
    primary, other = [], []
    for x, y, z in product(range(side), repeat=3):
        for a, b in combinations(range(3), 2):
            chosen = {(0, 1): x%2 == y%2 == 0,
                      (0, 2): x%2 == 1 and z%2 == 0,
                      (1, 2): y%2 == z%2 == 1}[(a, b)]
            (primary if chosen else other).append(plaquette(side, (x,y,z), a, b))
    volume = side**3
    assert sum(primary) == (1 << (3*volume)) - 1
    r0, r1 = independent(primary), independent(primary + other)
    assert (r0, r1) == (3*volume//4, 2*volume-2)
    print(side, r0, r1, r1-r0)


if __name__ == "__main__":
    for side in (4, 6, 8, 10):
        check(side)
    k = .221654626  # illustrative evaluation of both bounds, no assumption on Kc
    t = tanh(k)
    r = (t+t**3)/(1+t**4)
    previous = log(2) + 3*log(cosh(k)) + .75*log1p(t**4)
    print("old, new, delta", previous, previous + 1.25*log1p(r**4), 1.25*log1p(r**4))
