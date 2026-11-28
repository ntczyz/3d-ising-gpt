"""Integer six-neighbor source expansion with incremental odd-cut masks."""
from functools import lru_cache
from Cubic85 import DIRECTIONS, local_series


def plane_series(d,excess,offsets):
    order=d+excess
    if order>=28:
        raise ValueError("coordinate packing requires radius below 28")
    def site(x,y,z):
        return ((64+x)*128+64+y)*128+64+z
    def cuts(x,y,z):
        return sum(((1<<(64+v))-1)<<(128*j) for j,v in enumerate((x,y,z)))
    rows=local_series(order)
    masks=[(m,[(k,r[m]) for k,r in enumerate(rows) if r[m]])
           for m in range(1,64) if m.bit_count()%2]

    @lru_cache(None)
    def replacements(p):
        x,y,z=p//16384-64,(p//128)%128-64,p%128-64
        neighbors=[site(x+a,y+b,z+c) for a,b,c in DIRECTIONS]
        change=[cuts(x,y,z)^cuts(x+a,y+b,z+c) for a,b,c in DIRECTIONS]
        # Six directions cross six different coordinate cuts.
        return [(frozenset(neighbors[j] for j in range(6) if m>>j&1),
                 sum(change[j] for j in range(6) if m>>j&1),terms) for m,terms in masks if terms]

    @lru_cache(None)
    def calc(state,cut,n):
        if not state:
            return int(n==0)
        p=min(state)
        rest=state-{p}
        ans=0
        for nbr,change,terms in replacements(p):
            nxt=cut^change
            budget=n-nxt.bit_count()
            if terms[0][0]>budget:
                continue
            new=rest^nbr
            for k,c in terms:
                if k>budget:
                    break
                ans+=c*calc(new,nxt,n-k)
        return ans

    out={}
    for y,z in offsets:
        state=frozenset([site(0,0,0)])^frozenset([site(d,y,z)])
        cut=cuts(0,0,0)^cuts(d,y,z)
        bound=cut.bit_count()
        out[y,z]=[calc(state,cut,n) if n>=bound and (n-bound)%2==0 else 0
                  for n in range(d,order+1)]
    calc.cache_clear()
    return out
