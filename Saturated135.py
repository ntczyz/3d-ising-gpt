"""Rooted cubic even subgraphs through fourteen edges, with a full six-edge star."""
from collections import Counter
from itertools import product

origin = (0, 0, 0)
directions = tuple(tuple(s if i == d else 0 for i in range(3))
                   for d in range(3) for s in (-1, 1))


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def edge(a, b):
    return tuple(sorted((a, b)))


def paths(a, b, length, seen=()):
    if sum(abs(x-y) for x, y in zip(a, b)) > length:
        return
    if a == b:
        if length == 0:
            yield frozenset()
        return
    for d in directions:
        c = plus(a, d)
        if c == origin or c in seen:
            continue
        for tail in paths(c, b, length-1, seen+(a,)):
            yield tail | {edge(a, c)}


def pairings(s):
    if not s:
        yield ()
        return
    for k in range(1, len(s)):
        for tail in pairings(s[1:k]+s[k+1:]):
            yield ((s[0], s[k]),) + tail


def rooted(total):
    star = frozenset(edge(origin, d) for d in directions)
    assert total in (12, 14)
    budget = total - 6
    allowed = {pair: {n: list(paths(*pair, n)) for n in (2, 4)}
               for pairs in pairings(directions) for pair in pairs}
    graphs = set()
    for pairs in pairings(directions):
        for lengths in product((2, 4), repeat=3):
            if sum(lengths) != budget:
                continue
            for trail in product(*(allowed[pair][n] for pair, n in zip(pairs, lengths))):
                graph = star.union(*trail)
                if len(graph) == total:
                    graphs.add(graph)
    return graphs


def summarize(n):
    graphs = rooted(n)
    grades, marks = Counter(), Counter()
    for graph in graphs:
        degree = Counter(v for e in graph for v in e)
        assert degree[origin] == 6 and all(x % 2 == 0 for x in degree.values())
        marks[sum(x == 6 for x in degree.values())] += 1
        grades[tuple(sum(a[i] != b[i] for a, b in graph) for i in range(3))] += 1
    return len(graphs), dict(sorted(grades.items())), dict(marks)


if __name__ == "__main__":
    for total in (12, 14):
        print(total, summarize(total))
