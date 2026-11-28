"""Invert the measured spin correlation series on the finite causal cone.

For [t^n]h(p), every factor [t^k]g(q) used in a convolution expansion
satisfies k+distance(q,p)<=n: the other factors must cover p-q.
Only this triangle inequality and cubic symmetry are used to prune.
"""
from pathlib import Path
from itertools import permutations,product
from functools import lru_cache
from csv import reader


def canonical(v):
    return tuple(sorted(map(abs,v),reverse=True))


@lru_cache(None)
def orbit(p):
    return set(tuple(a*b for a,b in zip(q,s))
               for q in permutations(p) for s in product((-1,1),repeat=3))


def invert(target,N,g):
    hs=[]
    values=[]
    for n in range(N+1):
        row={}
        total_at_target=0
        for x in range(n+1):
            for y in range(min(x,n-x)+1):
                for z in range(min(y,n-x-y)+1):
                    p=(x,y,z)
                    if (n-sum(p))%2 or n+sum(abs(a-b) for a,b in zip(target,p))>N:
                        continue
                    value=int(n==0)
                    for j,h in enumerate(hs):
                        k=n-j
                        for w,c in h.items():
                            q=canonical((x-w[0],y-w[1],z-w[2]))
                            if sum(q)<=k:
                                value-=c*g[(*q,k)]
                    if value:
                        row.update(dict.fromkeys(orbit(p),value))
                    if p==target:
                        total_at_target=value
        hs.append(row)
        values.append(total_at_target)
    return values


if __name__=="__main__":
    import sys
    path=Path(__file__).with_name("Cross92.csv")
    g={tuple(v[:4]):v[4] for v in (list(map(int,r)) for r in reader(path.open()))}
    for p,k in [((1,1,1),11),((2,1,1),14),((2,2,1),17)]:
        if sys.argv[1:] and k>int(sys.argv[1]): continue
        print(p,invert(p,k,g))
