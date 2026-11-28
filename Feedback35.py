"""Exact relative t² coefficient of each band, computed in the original source basis."""
from collections import Counter
from itertools import combinations
from functools import lru_cache

def ladder(w):
    return [(2*i,2*i+1) for i in range(w)]+[(i,i+2) for i in range(2*w-2)]

def calc(n,es):
    es=[(1<<a)|(1<<b) for a,b in es]
    # signed counts indexed by (number of horizontal edges, boundary)
    depth=n//2+2
    H=[Counter() for _ in range(depth+1)]
    H[0][0]=1
    for e in es:
        for h in range(depth,0,-1):
            for b,v in H[h-1].items(): H[h][b^e]-=v
    def J(r,s,l):
        h=l+(s.bit_count()-r.bit_count())//2
        return H[h][r^s] if 0<=h<=depth else 0
    def nbr(s,k):
        return [s^e for e in es if (s^e).bit_count()==k]
    q=[(1,0)]
    for k in range(2,n+1,2):
        states=[sum(1<<a for a in v) for v in combinations(range(n),k)]
        def n0(s): return J(0,s,0)
        def times1(row,s): return -sum(row(r) for r in nbr(s,k))
        @lru_cache(None)
        def w1(s): return J(0,s,1)-times1(n0,s)
        def w2(s):
            # n2 gains wrap to grade k±2. The denominator has d2=J2-U_up U_up^T.
            lo=nbr(s,k-2); up=nbr(s,k+2)
            n2=J(0,s,2)-sum(n0(r) for r in lo)+sum(n0(r) for r in up)
            d2=sum(v*n0(s^edge) for edge,v in H[2].items() if (s^edge).bit_count()==k)
            d2-=sum(n0(b) for a in up for b in nbr(a,k))
            return n2-times1(w1,s)-d2
        q.append((sum(n0(s)**2 for s in states),sum(w1(s)**2+2*n0(s)*w2(s) for s in states)))
    return q

if __name__=='__main__':
    for w in range(1,8): print(w,calc(w*2,ladder(w)),flush=True)
