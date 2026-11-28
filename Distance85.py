"""Count endpoint source coefficients up to four edges above shortest length.

At these orders a simple path exhausts the edge set: every additional even
component would need at least six edges. Distances here are on the unwrapped
honeycomb; the same counts hold before any transverse winding can occur.
"""
from collections import Counter


def path_counts(d, extra=4):
    target = (d, 0, 0)
    start = (0, 0, 0)
    seen = {start}
    counts = Counter()
    limit = 2*d + extra

    def lower_distance(x, y):
        a, b = d-x, -y
        return 2*max(abs(a), abs(b), abs(a+b))

    def walk(x, y, upper, length):
        if (x, y, upper) == target:
            counts[length] += 1
            return
        if upper:
            neighbors = [(x, y, 0), (x-1, y, 0), (x, y-1, 0)]
            remaining = 1+min(lower_distance(a,b) for a,b,_ in neighbors)
        else:
            neighbors = [(x, y, 1), (x+1, y, 1), (x, y+1, 1)]
            remaining = lower_distance(x,y)
        if length+remaining > limit:
            return
        for p in neighbors:
            if p not in seen:
                seen.add(p)
                walk(*p, length+1)
                seen.remove(p)

    walk(*start, 0)
    return [counts[2*d+k] for k in range(0, extra+1, 2)]


if __name__ == "__main__":
    for d in range(1, 11):
        row = path_counts(d)
        assert row[:2] == [1, d*d]
        print(d, *row)
