"""Infinite-lattice bond series from all connected pressure supports of span <= 5."""
from functools import cache
from itertools import product
from math import comb
from Fold106 import graph


@cache
def boxed(sides):
    # E'/E avoids logarithm denominators; sizes are edge spans, not vertex counts.
    a,b,c = sides
    sites,edges = graph(a+1,list(product(range(b+1),range(c+1))))
    path = {0:0}
    cycles = []
    for k,(i,j) in enumerate(edges):
        edge = 1<<k
        if j not in path:
            path[j] = edge ^ path[i]
        else:
            cycles.append(edge ^ path[i] ^ path[j])
    even = [0]*11
    h = 0
    for k in range(1<<len(cycles)):
        if k:
            h ^= cycles[(k&-k).bit_length()-1]
        size = h.bit_count()
        if size<=10:
            even[size] += 1
    deriv = []
    for i in range(10):
        deriv.append((i+1)*even[i+1]-sum(even[j]*deriv[i-j] for j in range(1,i+1)))
    return deriv


def bulk(dim):
    result = [0]*10
    for sides in product(range(6),repeat=dim):
        if sum(sides)>5:
            continue
        # Two finite differences invert the number of positions, n-s+1.
        for shifts in product(*(range(min(2,n)+1) for n in sides)):
            weight = (-1)**sum(shifts)
            for h in shifts:
                weight *= comb(2,h)
            spans = [n-h for n,h in zip(sides,shifts)]+[0]*(3-dim)
            value = boxed(tuple(sorted(spans)))
            for i,v in enumerate(value):
                result[i] += weight*v
    bond = []
    for i,v in enumerate(result):
        num = v-(result[i-2] if i>=2 else 0)
        assert num%dim == 0
        bond.append(num//dim+int(i==1))
    return bond


if __name__ == "__main__":
    c2,c3 = bulk(2),bulk(3)
    diff = [b-2*a+int(i==1) for i,(a,b) in enumerate(zip(c2,c3))]
    print("square",c2[1::2],"cubic",c3[1::2],"mixed",diff[1::2])
    assert all(k%8==0 for k in diff)
