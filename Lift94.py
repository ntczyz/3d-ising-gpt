"""Fixed-size quotient checks for homogeneous or inhomogeneous coordinate parity."""
from collections import defaultdict
from itertools import combinations,product


def syndromes(m,scaled):
    full=(1<<(2*m*m))-1
    def shifts(x,y,b):
        return sum(1<<(((i//m+x)%m)*m+(i%m+y)%m)
                   for i in range(m*m) if b>>i&1)
    cs={}
    a,b=1,0
    for k in range(m):
        for x,y in product(range(m),repeat=2):
            w=shifts(x,y,a)|(shifts(x,y,b)<<(m*m))
            if scaled and w>>(2*m*m-1):
                w ^= full
            cs[(x,y,k)]=w
        a,b=b,a^shifts(1,0,b)^shifts(-1,0,b)^shifts(0,1,b)^shifts(0,-1,b)
    return cs


def stars(m,r):
    return {frozenset(tuple((q+(s*r if i==j else 0))%m for j,q in enumerate(c))
                      for s in (-1,1) for i in range(3))
            for c in product(range(m),repeat=3)}


def small4(scaled):
    cs=syndromes(4,scaled)
    seen=defaultdict(list)
    found=set()
    for p,q,r in combinations(cs,3):
        z=cs[p]^cs[q]^cs[r]
        for a,b,c in seen[z]:
            six=frozenset((p,q,r,a,b,c))
            if len(six)==6:
                found.add(six)
        seen[z].append((p,q,r))
    assert found==stars(4,1)
    return len(found)


def large8(scaled):
    cs=syndromes(8,scaled)
    # Modulo 4 the six sites project distinctly onto this unit octahedron.
    sites=[tuple((s if i==j else 0)%4 for j in range(3))
           for i in range(3) for s in (1,-1)]
    lifts=[[tuple(u+4*v for u,v in zip(site,k)) for k in product(range(2),repeat=3)]
           for site in sites]
    found=set()
    bykey=defaultdict(list)
    for p,q,r in product(*lifts[:3]):
        bykey[cs[p]^cs[q]^cs[r]].append((p,q,r))
    for a,b,c in product(*lifts[3:]):
        for p,q,r in bykey[cs[a]^cs[b]^cs[c]]:
            found.add(frozenset((a,b,c,p,q,r)))
    expect={q for q in stars(8,1) if
            {tuple(i%4 for i in v) for v in q}==set(sites)}
    assert found==expect
    return len(found)


if __name__=="__main__":
    for scaled in [False,True]:
        print(scaled,small4(scaled),large8(scaled))
