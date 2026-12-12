"""Coset enumerators for the exact 162 cases and local cube weights. No numerical interpolation."""
from collections import Counter, defaultdict
from itertools import product, permutations
from pathlib import Path
import json
from TestPos162 import children, positive, ONE


def graph(shape, order):
    points = list(product(*map(range, shape)))
    bits = [('xyz'.index(tok[0]), int(tok[1:])) for tok in order.split()]
    codes = [sum((((x[a] ^ (x[a] >> 1)) >> k) & 1) << h
                 for h, (a, k) in enumerate(bits)) for x in points]
    edges = [tuple(sorted((codes[i], codes[j])))
             for i, x in enumerate(points) for j, y in enumerate(points)
             if i < j and sum(abs(a-b) for a, b in zip(x, y)) == 1]
    return len(bits), edges


def cycles(edges):
    """Eliminate incidence columns, retaining a basis of the cycle kernel."""
    pivots = {}
    for i, (u, v) in enumerate(edges):
        col, word = (1 << u) ^ (1 << v), 1 << i
        while col:
            j = col.bit_length() - 1
            if j not in pivots:
                pivots[j] = col, word
                break
            c, w = pivots[j]
            col ^= c
            word ^= w
        else:
            yield word


def tags(edges, d):
    """A mask bit records the XOR of the two lifts. The upper lift continues."""
    columns, ends = [0]*len(edges), []
    width = 0
    for i in range(d):
        keys = {}
        for j, (u, v) in enumerate(edges):
            if (u & ((1 << i) - 1)) != (1 << i) - 1:
                continue
            x, y = u >> (i+1), v >> (i+1)
            if x != y:
                k = keys.setdefault((x, y), len(keys))
                columns[j] |= 1 << (width+k)
        width += len(keys)
        ends.append((1 << width)-1)
    return columns, ends


def linear(columns, word):
    ans = 0
    while word:
        ans ^= columns[(word & -word).bit_length()-1]
        word &= word-1
    return ans


def symbolic_fold(edges, fields, rows, level=0):
    """Divide out all spin factors of two. Positive coefficients at t=1/B."""
    if len(fields) == 1:
        return fields[0][0]
    total = 0
    for e, f in children(edges, fields):
        if positive(e, f):
            value = symbolic_fold(e, f, rows, level+1)
            rows[level][value] += 1
            total += value
    return total


def split_branch(mask, edges):
    """Each full cube uses the low three bits. Bits 0,1,2 are local x,y,z."""
    cubes = {u >> 3: 0 for pair in edges for u in pair}
    external = 0
    for i, (u, v) in enumerate(edges):
        if mask >> i & 1:
            if (u >> 3) != (v >> 3):
                external += 1
            else:
                k = (u ^ v).bit_length()-1
                j = ((u & ((1 << k)-1)) | ((u >> (k+1)) << k)) & 3
                cubes[u >> 3] |= 1 << (4*k+j)
    return external, list(cubes.values())


def local_word(a, b, c):
    return (3*(a ^ c)) | ((b ^ c)*12) | (48*a) | (192*b) | (3840*c)


KERNEL = [local_word(*bits) for bits in product(range(2), repeat=3)]


def seq(mask):
    return tuple(sorted((mask ^ v).bit_count() for v in KERNEL))


def inventory():
    all_cosets = {i for i in range(4096) if i == min(i ^ v for v in KERNEL)}
    rows = Counter(seq(i) for i in all_cosets)
    assert len(rows) == 21 and sum(rows.values()) == 512
    return [dict(index=i, powers=powers, multiplicity=rows[powers])
            for i, powers in enumerate(sorted(rows))]


def boundary_inventory():
    edges = [(v,v^(1 << j)) for j in range(3) for v in range(8) if not (v >> j)&1]
    columns = [(1 << x) ^ (1 << y) for x,y in edges]
    assert all(linear(columns, word) == 0 for word in KERNEL)
    labels = {r['powers']:r['index'] for r in inventory()}
    cosets = defaultdict(list)
    for i in range(4096):
        if i == min(i ^ v for v in KERNEL):
            cosets[linear(columns, i)].append(seq(i))
    assert len(cosets) == 128 and all(len(v) == 4 for v in cosets.values())

    def transform(mask, p, h):
        return sum(((mask >> v)&1) << (h ^ sum(((v >> j)&1) << i for i,j in enumerate(p)))
                   for v in range(8))

    orbits = defaultdict(list)
    for s in cosets:
        r = min(transform(s,p,h) for p in permutations(range(3)) for h in range(8))
        orbits[r].append(s)

    result = []
    poly = lambda s: tuple(sorted(sum(cosets[s],())))
    for r, orbit in sorted(orbits.items()):
        assert all(poly(s) == poly(r) for s in orbit)
        result.append(dict(mask=r, size=len(orbit),
            labels=sorted(labels[k] for k in cosets[r]),
            coefficients=[poly(r).count(k) for k in range(13)]))
    assert len(result) == 14 and len(set(map(poly,cosets))) == 12
    assert poly(23) == poly(30) and poly(27) == poly(60)
    return result


def run(shape, order, levels):
    d, edges = graph(shape, order)
    E = len(edges)
    basis = list(cycles(edges))
    columns, ends = tags(edges, d)
    # B exceeds the total coefficient mass of every normalized branch.
    shift = len(basis)+1
    B = 1 << shift
    words = [(0,0)]
    for b in basis:
        x = linear(columns, b)
        words += [(s ^ b, z ^ x) for s, z in words]
    grouped = [defaultdict(int) for _ in ends]
    reprs = {}
    for word, z in words:
        value = 1 << ((E-word.bit_count())*shift)
        for row, bits in zip(grouped, ends):
            row[z & bits] += value
        reprs.setdefault(z, word)
    folded = [Counter() for _ in ends]
    root = symbolic_fold(dict.fromkeys(edges, (B,1)), [ONE]*(1 << d), folded)
    assert root == sum(grouped[-1].values())
    examples = []
    summary = []
    for row, old, poly in zip(grouped, levels, folded):
        assert Counter(row.values()) == poly and poly.total() == old['kept']
        numeric = defaultdict(list)
        for p in poly:
            coeff = [(p >> ((E-j)*shift)) & (B-1) for j in range(E+1)]
            assert sum(coeff) * old['kept'] == len(words)
            numeric[sum(v*3**(E-j) for j,v in enumerate(coeff))].append(coeff)
        assert len(numeric) == old['distinct']
        assert Counter(sum(poly[sum(v << ((E-j)*shift) for j, v in enumerate(c))]
                           for c in cs) for cs in numeric.values()) == Counter(
                               {int(k):v for k,v in old['multiplicities'].items()})
        for cs in numeric.values():
            if len(cs) > 1:
                examples.append(dict(depth=len(summary)+1, coefficients=cs))
        summary.append([len(row), len(numeric), len(poly)])
    cube_test = set(order.split()[:3]) == {'x0','y0','z0'} and all(i%2 == 0 for i in shape)
    if cube_test:
        for z, word in reprs.items():
            e, loc = split_branch(word, edges)
            m = E-12*len(loc)
            weight = B**(m-e)
            for cube in loc:
                weight *= sum(B**(12-k) for k in seq(cube))
            assert weight == grouped[-1][z]
            assert len(words) == len(reprs)*8**len(loc)
    half = set()
    for p in folded[-1]:
        coeff = [(p >> ((E-j)*shift)) & (B-1) for j in range(E+1)]
        assert not any(coeff[1::2])
        half.add(sum(c << (E//2-j) for j,c in enumerate(coeff[::2])))
    if order == 'x0 y0 z0 z1':
        assert len(half) == 17 and len(folded[-1]) == 19
        labels = {r['powers']:r['index'] for r in inventory()}
        samples = [([(4,12),(4,6),(12,14),(6,14)], 2, 1),
                   ([(0,4),(0,2),(4,6),(2,6),(8,12),(12,14),(8,10),(10,14)], 0, 17)]
        for ring,e,i in samples:
            mask = sum(1 << edges.index(pair) for pair in ring)
            assert linear([(1 << x) ^ (1 << y) for x,y in edges],mask) == 0
            ex, cubes = split_branch(mask,edges)
            assert e == ex and all(labels[seq(c)] == i for c in cubes)
    return dict(profile=summary, cube_test=cube_test, coincidences=examples, half=len(half))


def main():
    records = json.loads(Path(__file__).with_name('TestPos162.json').read_text())
    result = dict(local=inventory(), boundary=boundary_inventory(), checks=[])
    n = 0
    for item in records:
        cases = defaultdict(list)
        for order in item['orders']:
            data = run(item['shape'], order, item['levels'])
            cases[json.dumps(data)].append(order)
            n += 1
        for key, orders in cases.items():
            v = dict(shape=item['shape'], orders=orders, **json.loads(key))
            print(v['shape'], orders[0], len(orders), v['profile'], flush=True)
            result['checks'].append(v)
    assert n == 55
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n',encoding='utf8')


if __name__ == '__main__':
    main()
