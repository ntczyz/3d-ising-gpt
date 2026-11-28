"""Ranks of actual dyadic torus marginals, and microscopic Fourier signs."""
from itertools import product
from random import Random

from Gauss92 import cubic, source_summer
from Laurent92 import adjacency, moment


def quotient_rank(generators, sites):
    pivots = {}

    def insert(row):
        while row:
            key = row.bit_length()
            if key not in pivots:
                pivots[key] = row
                return
            row ^= pivots[key]

    for row in generators:
        insert(row)
    initial = len(pivots)
    for i in sites:
        insert(1 << i)
    return len(pivots) - initial


def check(L):
    sites, _, black, white, rows = cubic((L,)*3)
    cols = [0]*len(white)
    for i, row in enumerate(rows):
        while row:
            bit = row & -row
            cols[bit.bit_length()-1] ^= 1 << i
            row ^= bit
    M = L//2
    sampled = [i for i,b in enumerate(black) if all(x%2==0 for x in sites[b])]
    rank = quotient_rank(cols, sampled)
    assert rank == 2*M*M-1
    slab = sum(quotient_rank(gen, (i for i,b in enumerate(part) if sites[b][2]<2))
               for gen,part in ((cols,black),(rows,white)))
    assert slab == 2*L*L
    _, total = source_summer(rows)
    global_check = sum(1 << i for i in sampled if sites[black[i]][2] in (0,2))
    assert total(global_check,0) == total()
    print(f"L={L}: coarse marginal rank {rank}, slab rank {slab}")


if __name__ == "__main__":
    for L in (4,8,16):
        check(L)
    rng = Random(93)
    points = list(product(range(3), repeat=3))
    for _ in range(100):
        s = set(rng.sample(points,rng.randrange(1,10)))
        for source in (s,adjacency(s)):
            doubled = {tuple(2*x for x in p) for p in source}
            assert moment(doubled) == abs(moment(source))
    print("200 dilation comparisons passed")
