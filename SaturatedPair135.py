"""Minimum even completions for two required cubic stars in the infinite grid."""
from collections import Counter, deque
from functools import cache
from itertools import combinations_with_replacement, product

from Saturated135 import directions, edge, origin, plus


def pair_completion(offset):
    centers = {origin, offset}
    mandatory = frozenset(edge(v, plus(v, d)) for v in centers for d in directions)
    deg = Counter(v for e in mandatory for v in e)
    odd = tuple(sorted(v for v, n in deg.items() if n % 2))

    def distances(start):
        dist = {start: 0}
        queue = deque([start])
        while not all(v in dist for v in odd):
            v = queue.popleft()
            for d in directions:
                u = plus(v, d)
                if u not in dist and u not in centers:
                    dist[u] = dist[v]+1
                    queue.append(u)
        return dist

    dist = {x: distances(x) for x in odd}

    @cache
    def shortest(a, b):
        if a == b:
            return (frozenset(),)
        result = []
        for d in directions:
            u = plus(a, d)
            if dist[b].get(u) == dist[b][a]-1:
                result.extend(t | {edge(a, u)} for t in shortest(u, b))
        return tuple(result)

    @cache
    def match(s):
        if not s:
            return 0, ((),)
        best = None
        winners = []
        for k in range(1, len(s)):
            a, b = s[0], s[k]
            length, tails = match(s[1:k]+s[k+1:])
            cost = length + dist[a][b]
            if best is None or cost < best:
                best, winners = cost, []
            if cost == best:
                winners.extend(((a,b),)+tail for tail in tails)
        return best, tuple(winners)

    extra, matchings = match(odd)
    graphs = set()
    for pairs in matchings:
        for paths in product(*(shortest(a, b) for a, b in pairs)):
            g = mandatory.union(*paths)
            assert len(g) == len(mandatory)+extra
            degree = Counter(v for e in g for v in e)
            assert all(x%2 == 0 for x in degree.values())
            graphs.add(g)
    others = Counter(sum(d == 6 for d in Counter(v for e in g for v in e).values())
                     for g in graphs)
    return len(mandatory)+extra, len(graphs), dict(others)


if __name__ == "__main__":
    for r in range(1,4):
        for offset in combinations_with_replacement(range(r+1),3):
            if sum(offset) == r:
                print(offset, pair_completion(offset))
