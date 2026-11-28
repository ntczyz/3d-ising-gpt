"""Infinite honeycomb spin products by the exact three-neighbor conditional mean.

Each nonconstant branch costs at least one Taylor order. Thus a requested
coefficient only explores a finite neighborhood, without an imposed boundary.
"""
from functools import lru_cache
from math import comb


@lru_cache(None)
def cut_bound(state):
    best = 0
    for axis in (0, 1, 2):
        heights = sorted(2*(x if axis==0 else y if axis==1 else x+y)-u for x,y,u in state)
        best = max(best, sum(b-a for a,b in zip(heights[::2],heights[1::2])))
    return best


@lru_cache(None)
def coeff(state, n):
    if n<0:
        return 0
    if not state:
        return int(n==0)
    if n<cut_bound(state) or n%2!=sum(u for x,y,u in state)%2:
        return 0
    x,y,u = state[0]
    step = 1-2*u
    nbr = ((x,y,1-u),(x+step,y,1-u),(x,y+step,1-u))
    rest = set(state[1:])
    singles = [tuple(sorted(rest^{p})) for p in nbr]
    triple = tuple(sorted(rest^set(nbr)))
    return (sum(coeff(s,n-1)+coeff(s,n-3) for s in singles)
            -2*coeff(triple,n-3)-3*coeff(state,n-2))


def axial(d, excess):
    state = ((0,0,0),(d,0,0))
    return [coeff(state,2*d+2*k) for k in range(excess//2+1)]


if __name__ == "__main__":
    for d in range(1,11):
        row = axial(d,8)
        assert row[:4] == [1,d*d,comb(d,2)**2+2*d,comb(d,3)**2+2*d**3]
        print(d, *row, flush=True)
        coeff.cache_clear()
        cut_bound.cache_clear()
