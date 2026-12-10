"""Highest-pole moments at q=-1 on the infinite transverse grid, by translations."""
from collections import Counter
from itertools import combinations


def shape(points):
    ox = min(x for x, y in points)
    oy = min(y for x, y in points)
    return tuple(sorted((x - ox, y - oy) for x, y in points))


directions = ((1, 0), (-1, 0), (0, 1), (0, -1))


def hops(vector):
    result = Counter()
    for sites, weight in vector.items():
        occupied = set(sites)
        for x, y in sites:
            rest = occupied - {(x, y)}
            for dx, dy in directions:
                target = (x + dx, y + dy)
                if target not in occupied:
                    result[shape(rest | {target})] += weight
    return result


if __name__ == "__main__":
    from sympy import Matrix
    v = Counter(shape({(0, 0), *leaves}) for leaves in combinations(directions, 3))
    moments = []
    for k in range(7):
        squared = sum(a*a for a in v.values())
        assert squared % 4 == 0
        moments.append(squared // 4)
        assert max(max(x for x,y in s) for s in v) == k + 2
        print(k, len(v), moments[-1])
        if k < 6:
            v = hops(v)
    assert moments[:2] == [1,17]
    for size in range(1,5):
        det = Matrix(size, size, lambda i,j: moments[i+j]).det()
        assert det > 0
        print("Hankel determinant", size, det)
