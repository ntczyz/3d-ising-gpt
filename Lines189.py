"""Arbitrary vertical edge multiset. Only the function spin(mask) is
required from a horizontal layer. Activities s_e=tanh k_e are independent.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product,combinations_with_replacement

def merged(words):
    return tuple(sorted(y for x in words for y in x))
def builds(n,slab,order):
    if not slab:
        if order==0:yield ()
        return
    z=slab[0]
    for d in range(1 if z==0 else 2,order+1,2):
        for prefix in combinations_with_replacement(range(n),d):
            for rest in builds(n,slab[1:],order-d):
                yield tuple((z,i) for i in prefix)+rest
def words(n,m):
    for width in range(1,(m+3)//2):
        for left in range(1-width,1):
            yield from builds(n,range(left,left+width),m)

def vertical(spin,root):
    @lru_cache(None)
    def moment(A):
        sites=defaultdict(int)
        for z,i in A:
            sites[z]^=1<<i
            sites[z+1]^=1<<i
        p=1
        for v in sites.values():
            if v.bit_count()%2:return 0
            p*=spin(v)
        return p
    @lru_cache(None)
    def response(A):
        if not A:return 0
        levels=Counter(z for z,i in A)
        if not levels[0] or max(levels)-min(levels)+1!=len(levels):return 0
        if any(t%2!=int(z==0) for z,t in levels.items()):return 0
        u=Counter(A)
        total=moment(A+((0,root),)) if len(u)==len(A) else 0
        singles=tuple(u)
        for mask in range(1,1<<len(singles)):
            if mask.bit_count()%2:continue
            B=tuple(x for j,x in enumerate(singles) if mask>>j&1)
            val=moment(B)
            if val:
                rest=tuple(sorted((u-Counter(B)).elements()))
                total-=val*response(rest)
        return total
    return response
