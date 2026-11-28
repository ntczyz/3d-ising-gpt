"""Exact 3x3x3 conditional parity products, evaluated by direct spin enumeration."""
from fractions import Fraction
from itertools import product
from math import log, prod

vertices = list(product(range(-1, 2), range(-1, 2), range(3)))
quartet = [(1, 0, 1), (-1, 0, 1), (0, 1, 1), (0, -1, 1)]
edges = [(i, j) for i, p in enumerate(vertices) for j, q in enumerate(vertices[:i])
         if sum(abs(a-b) for a, b in zip(p, q)) == 1]

def hidden(p, turning):
    x, y, z = p
    n = sum(p)
    if turning:
        x -= (n+2)//3
        y -= (n+1)//3
    return (x+2*y) % 3 == 0

def parity_ratio(turning):
    active = [i for i, p in enumerate(vertices) if hidden(p, turning)]
    free = [vertices.index(p) for p in quartet]
    assert set(active).isdisjoint(free)
    spins = [1 if z <= 1 else -1 for x, y, z in vertices]
    products = {1: 1, -1: 1}
    # exp(K)=5/4; the common denominator per bond cancels in the ratio.
    weights = [25**i * 16**(len(edges)-i) for i in range(len(edges)+1)]
    for arm in product((-1, 1), repeat=4):
        for i, s in zip(free, arm):
            spins[i] = s
        total = 0
        for internal in product((-1, 1), repeat=len(active)):
            for i, s in zip(active, internal):
                spins[i] = s
            total += weights[sum(spins[i] == spins[j] for i, j in edges)]
        products[prod(arm)] *= total
    return Fraction(products[1], products[-1])

def check_diamonds():
    # Positive integer bond weights, proportional to exp(K*s_i*s_j).
    adj = {i: [] for i in range(len(vertices))}
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    def colour(p):
        x, y, z = p
        return (x+2*y-int(sum(p)%3 == 1))%3
    even = [i for i,p in enumerate(vertices) if sum(p)%2 == 0 and colour(p)<2]
    odd = [i for i,p in enumerate(vertices) if sum(p)%2 and colour(p)==0]
    free = set(even+odd)
    s = [1 if z <= 1 else -1 for x,y,z in vertices]
    weights = [25**i*16**(len(edges)-i) for i in range(len(edges)+1)]
    exact = 0
    for values in product((-1,1),repeat=len(free)):
        for i,v in zip(even+odd,values):
            s[i] = v
        exact += weights[sum(s[i]==s[j] for i,j in edges)]
    links = {i:set() for i in odd}
    for i in even:
        ends = [j for j in adj[i] if j in free]
        assert set(ends)<=set(odd) and len(ends)<=2
        if len(ends)==2:
            a,b = sorted(ends,key=lambda j:sum(vertices[j]))
            assert sum(vertices[b])-sum(vertices[a])==2
            links[a].add(b)
    assert all(len(L)<=1 for L in links.values())
    assert len(set.union(set(),*links.values())) == sum(map(len,links.values()))
    other_edges = [(i,j) for i,j in edges if i not in even and j not in even]
    folded = 0
    for values in product((-1,1),repeat=len(odd)):
        for i,v in zip(odd,values):
            s[i] = v
        part = prod(25 if s[i]==s[j] else 16 for i,j in other_edges)
        for i in even:
            part *= sum(prod(25 if u==s[j] else 16 for j in adj[i]) for u in (-1,1))
        folded += part
    assert exact==folded
    print(f'diamond check: {len(free)}/{len(vertices)} finite-box sites summed exactly')

if __name__ == '__main__':
    t = Fraction(9, 41)
    for turning in (False, True):
        ratio = parity_ratio(turning)
        expected = 1 if turning else (1-(2*t/(1+t*t))**4)**2
        assert ratio == expected
        print(f'turning={turning} parity ratio={ratio} quartic={log(ratio)/16:.12g}')
    check_diamonds()
