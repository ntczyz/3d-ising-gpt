"""Coset distances and exact zero order for a genuine uniformly coupled 4-cube."""
from collections import Counter, deque
from math import comb

from Interference109 import Dirichlet


def zero_order(grid,c):
    # The only layer left free after pinning layers 0,1,2 is layer 3.
    # Its two neighbours are 0 (all positive) and c. Omitted pinned
    # bonds give just a monomial times an exponential, nonzero at K*.
    coeff = Counter()
    for v in range(1<<grid.n):
        x,_,y,_ = grid.moves(v)
        broken = (v^x).bit_count()+(v^y).bit_count()+v.bit_count()+(v^c).bit_count()
        coeff[broken] += 1
    units = [(1,0),(0,-1),(-1,0),(0,1)]
    for k in range(max(coeff)+1):
        a = b = 0
        for power,count in coeff.items():
            if power>=k:
                p,q = units[(power-k)%4]
                a += count*comb(power,k)*p
                b += count*comb(power,k)*q
        if a or b:
            return k
    raise AssertionError("nonzero integer polynomial")


if __name__ == "__main__":
    grid = Dirichlet(4)
    columns = set()
    for layer in range(4):
        for i in range(16):
            for axis in range(3):
                h,_,_ = grid.info((layer,i,axis),0,0)
                columns.add(grid.H(h[2]))
    dist = {0:0}
    todo = deque([0])
    while todo:
        v = todo.popleft()
        for s in columns:
            u = v^s
            if u not in dist:
                dist[u] = dist[v]+1
                todo.append(u)
    assert len(dist)==256
    # For these two pinned initial planes use an actual nonzero base weight
    # to identify the affine offset rather than assuming its sign.
    seed = next(v for v in range(1<<16) if zero_order(grid,v)==0)
    offset = grid.H(seed)
    far = next(v for v in range(1<<16) if dist[grid.H(v)^offset]==max(dist.values()))
    actual = zero_order(grid,far)
    assert actual>=max(dist.values())
    print("coset distance histogram",sorted(Counter(dist.values()).items()))
    print("seed",seed,"pinned centre",far,"distance",max(dist.values()),"physical order",actual)
