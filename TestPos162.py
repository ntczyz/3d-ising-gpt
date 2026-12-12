"""Strictly positive branch count and exact weight multiplicities."""
from collections import Counter, defaultdict
from itertools import permutations, product
from pathlib import Path
import json
from TestFold161 import ONE, ZERO, multiply, split, fold


def positive(edges, fields):
    plus = len(fields)
    parent = list(range(plus + 1))

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    forced = []
    for (i, j), (a, b) in [*edges.items(), *(((i, plus), f) for i, f in enumerate(fields))]:
        assert a >= 0 and b >= 0 and a+b > 0
        if a == 0:
            forced.extend([i, j])
        elif b:
            parent[root(i)] = root(j)
    return all(k == root(plus) or count % 2 == 0
               for k, count in Counter(map(root, forced)).items())


def children(edges, fields):
    # Endpoints are ordered once on input. Projection preserves this order.
    m = len(fields)//2
    seam = [ONE]*m
    lifts = defaultdict(lambda: [ONE, ONE])
    for (i, j), pair in edges.items():
        a, b = i//2, j//2
        if a == b:
            seam[a] = pair
        else:
            lifts[a, b][i % 2] = pair
    unary = [[multiply(w, seam[i]) for w in split(*fields[2*i:2*i+2])] for i in range(m)]
    choices = [[(e, w, ((1 << e[0]) ^ (1 << e[1])) * s)
                for s, w in enumerate(split(*v)) if w != ZERO] for e, v in lifts.items()]
    for selected in product(*choices):
        odd = 0
        for _, _, mask in selected:
            odd ^= mask
        f = [u[odd >> i & 1] for i, u in enumerate(unary)]
        if ZERO not in f:
            yield {e: w for e, w, _ in selected}, f


def solve(edges, fields, levels, depth=0):
    if len(fields) == 1:
        return 2*fields[0][0]
    row = levels[depth]
    values = []
    for e, f in children(edges, fields):
        row['local'] += 1
        if positive(e, f):
            values.append(solve(e, f, levels, depth+1))
    k = len(values)
    assert k and not k & (k-1)
    row['children'][k] += 1
    row['weights'].update(values)
    row['sibling_distinct'][len(set(values))] += 1
    return sum(values) << (len(fields)//2)


def run(shape, order, q=3, p=1):
    n = 1 << len(order)
    points = list(product(*map(range, shape)))
    codes = [sum((((x[a] ^ (x[a] >> 1)) >> k) & 1) << h
                 for h, (a, k) in enumerate(order)) for x in points]
    edges = {tuple(sorted((codes[i], codes[j]))): (q, p)
             for i, x in enumerate(points) for j, y in enumerate(points)
             if i < j and sum(abs(a-b) for a, b in zip(x, y)) == 1}
    counts = Counter()
    raw = fold(n, edges, [ONE]*n, counts, merge=True)
    levels = [dict(local=0, children=Counter(), weights=Counter(), sibling_distinct=Counter())
              for _ in order]
    value = solve(edges, [ONE]*n, levels)
    assert raw == value
    for d, row in enumerate(levels):
        row['raw'] = counts[n >> d]
        weights = row.pop('weights')
        row['kept'] = weights.total()
        row['distinct'] = len(weights)
        row['multiplicities'] = Counter(weights.values())
        row['min'] = min(weights)
        row['max'] = max(weights)
        assert len(row['children']) == 1
    return dict(shape=shape, q=q, p=p, folded=value, levels=levels)


def main():
    # Positive parent, two locally valid choices but one zero child.
    test = list(children({(1, 3): (3, 1)}, [(3, 1), ONE, (3, 1), ONE]))
    assert [positive(e, f) for e, f in test] == [True, False]
    assert [fold(2,e,f,Counter(),True) for e,f in test] == [108,0]
    results = []
    for box in [(2,2,2), (3,2,2), (2,2,4), (2,2,5)]:
        bits = [(a,k) for a, size in enumerate(box)
                for k in reversed(range((size-1).bit_length()))]
        groups = defaultdict(list)
        for order in permutations(bits) if box[2] < 5 else [bits]:
            data = run(box, order)
            groups[json.dumps(data, sort_keys=True)].append(' '.join('xyz'[a]+str(k) for a,k in order))
        for key, orders in groups.items():
            item = dict(json.loads(key), orders=orders)
            results.append(item)
            print(box, orders[0], len(orders), [(r['raw'], r['kept'], r['distinct'])
                                                for r in item['levels']])
    Path(__file__).with_suffix('.json').write_text(json.dumps(results, indent=2)+'\n', encoding='utf8')


if __name__ == '__main__':
    main()

