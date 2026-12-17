"""Independent infinite-lattice check. Use site inclusion-exclusion on all connected
supports, not a path enumeration or the two-copy representation. Q_R is the
probability that the root is negative when every site outside R is fixed plus.
Conditional magnetization gain at a pinned site j equals twice the connected
coefficients of Q_R whose support contains j. Degrees in x are kept exactly.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod
from fractions import Fraction as Q

o = (0,0,0)


def neighbours(v):
    return [(v[0]+dx,v[1]+dy,v[2]+dz) for dx,dy,dz in
            ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))]


@lru_cache(None)
def near(v):
    return frozenset(neighbours(v))


def connected(limit):
    states = {frozenset([o])}
    for k in range(1,limit+1):
        yield states
        if k==limit:
            break
        states = {s | {v} for s in states for v in set().union(*(near(w) for w in s))-s}


def subsets(v):
    for i in range(len(v)+1):
        yield from combinations(v,i)


@lru_cache(None)
def coeffs(R,n):
    # Directly divide finite partition polynomials on the induced graph.
    Z=[Counter() for _ in range(n+1)]
    P=[Counter() for _ in range(n+1)]
    for A in subsets(R):
        k=len(A)
        b=3*k-sum(u in near(v) for u,v in combinations(A,2))
        Z[k][b]+=1
        if o in A:
            P[k][b]+=1
    for j in range(1,n+1):
        for i in range(1,j):
            for a,c in Z[i].items():
                for b,d in P[j-i].items():
                    P[j][a+b]-=c*d
    return P


def compute(j,n,states):
    # Möbius transform, aggregating weights of repeated induced graphs first.
    weights=Counter()
    sizes=[]
    for k,g in enumerate(states[:n],1):
        supports=[s for s in g if j in s]
        sizes.append(len(supports))
        for s in supports:
            for r in subsets(sorted(s-{o})):
                weights[(o,)+r]+=(-1)**(k-len(r)-1)
    out=[Counter() for _ in range(n+1)]
    for R,w in weights.items():
        if w:
            for i,c in enumerate(coeffs(R,n)):
                for a,d in c.items():
                    out[i][a]+=w*d
    return [{a:p for a,p in c.items() if p} for c in out],sizes


def shifted(a,n):
    return {a+i: (-1)**i*comb(n,i) for i in range(n+1)}


def check(j,states):
    d=sum(j)
    out,sizes=compute(j,d+2,states)
    P=factorial(d)//prod(factorial(i) for i in j)
    rho=Q(d*d-sum(i*i for i in j),2*d)
    h=shifted(2*d+3,d)
    lead={a:P*c for a,c in h.items()}
    second=Counter()
    for a,c in h.items():
        second[a+3]-=P*(2*d+1)*c
        for k,t in shifted(2,1).items():
            second[a+k]+=P*(4*d+6)*c*t
        for k,t in shifted(1,2).items():
            second[a+k]+=P*rho*c*t
    assert not any(out[:d+1]) and out[d+1]==lead
    assert out[d+2]=={a:p for a,p in second.items() if p}
    print("target",j,"support counts",sizes[-2:],"paths",P,"half bends",rho,
          "feedback for half the gain",sorted(out[d+2].items()))


if __name__=="__main__":
    states=list(connected(6))
    print("all connected supports through order 6",[len(s) for s in states])
    for j in [(1,0,0),(2,0,0),(1,1,0),(3,0,0),(2,1,0),(1,1,1),
              (4,0,0),(3,1,0),(2,2,0),(2,1,1)]:
        check(j,states)
    print("Exact polynomial agreement for all nonzero displacement orbits through distance 4.")
