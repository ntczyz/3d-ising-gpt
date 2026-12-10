"""Count the transverse embeddings without using the long-spine rigidity rule."""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def neighbors(site):
    x, y = site
    return {(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)}


def embeddings(length):
    counts = [0] * (length + 1)

    def visit(path, seen):
        if len(path) <= length:
            for new in neighbors(path[-1]) - seen:
                visit(path + [new], seen | {new})
            return
        leaves = set()
        for i in range(1, length):
            forced = neighbors(path[i]) - {path[i-1], path[i+1]}
            if forced & (seen | leaves):
                return
            leaves.update(forced)
        bends = sum(a[0] != c[0] and a[1] != c[1]
                    for a, c in zip(path, path[2:]))
        ends = [neighbors(site) - seen - leaves for site in (path[0], path[-1])]
        for left in combinations(ends[0], 2):
            counts[bends] += sum(not (set(left) & set(right))
                                 for right in combinations(ends[1], 2))

    visit([(0, 0)], {(0, 0)})
    assert all(n % 2 == 0 for n in counts)
    return [n // 2 for n in counts]


def susceptibility(t, p):
    return (1-t*t)/(1-2*t+(p+1)*t*t-p*t*t/(1-2*t+2*t*t))


def main():
    t = Fraction(11, 50)
    h = [susceptibility(t, p) for p in range(3)]
    q = t*t*(h[0]**2+2*h[1]**2+h[2]**2)
    counts = {length: embeddings(length) for length in range(1, 11)}
    assert [sum(row) for row in counts.values()] == [18, 38] + [50]*8
    assert all(row[:3] == [18, 24, 8] and not any(row[3:])
               for length, row in counts.items() if length >= 3)
    tail = 50*t*t*Fraction("0.00000014561686601478")*q**20/(1-q)
    assert tail < Fraction(137, 10**14)
    report = dict(embeddings_per_site_by_bend_count=counts,
                  susceptibility_bounds=list(map(str, h)), norm=str(q),
                  tail_at_109_over_500_using_envelope_at_11_over_50=str(tail))
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n")
    print("L=1..10", [sum(row) for row in counts.values()],
          "norm", float(q), "all-embedding tail after 20", float(tail))


if __name__ == "__main__":
    main()
