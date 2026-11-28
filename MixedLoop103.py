"""Mixed first returns in both transverse directions; independent planar edge test."""
from collections import defaultdict
from functools import cache
from itertools import product
from math import comb


@cache
def simple_words(counts, tail=()):
    if not any(counts):
        return 1
    total = 0
    # +x, +y, -y, +z, -z.  Slabs are separated by +x.
    for step, count in enumerate(counts):
        if not count:
            continue
        if step and tail and (tail[-1], step) in ((1,2),(2,1),(3,4),(4,3)):
            continue
        local = tail + (step,)
        if len(local) == 4 and set(local) == {1,2,3,4}:
            continue
        left = list(counts)
        left[step] -= 1
        total += simple_words(tuple(left), local[-3:])
    return total


def mixed(d, m, n):
    simple = loss = 0
    for k in range(d):
        j = d-1-k
        for a, b in product(range(2), repeat=2):
            simple += (simple_words((k,m+a,a,n+b,b))
                       * simple_words((j,m+1-a,1-a,n+1-b,1-b)))
        def minimal_and_turns(k):
            length = k+m+n
            words = comb(length,m) * comb(k+n,n)
            turns = 2*m*n*words // length if length else 0
            return words, turns
        left, turns_l = minimal_and_turns(k)
        right, turns_r = minimal_and_turns(j)
        loss += 4*(m+n)*left*right - turns_l*right - turns_r*left
    return simple, loss


def planar_square(m,n):
    # At d=1 the mark selects a planar correlation on either side independently.
    sites = list(product(range(-1,m+2), range(-1,n+2)))
    index = {p:i for i,p in enumerate(sites)}
    edges = [(index[p], index[q], axis) for p in sites for axis,q in
             enumerate(((p[0]+1,p[1]),(p[0],p[1]+1))) if q in index]
    last = {i:k for k,e in enumerate(edges) for i in e[:2]}
    def graph(source):
        state = {(source,0,0):1}
        for k,(i,j,axis) in enumerate(edges):
            end = sum(1<<a for a in (i,j) if last[a]==k)
            out = defaultdict(int)
            for (mask,y,z),v in state.items():
                for take in (0,1):
                    h = mask ^ (((1<<i)|(1<<j)) if take else 0)
                    u,w = y+take*(axis==0),z+take*(axis==1)
                    if not h & end and u<=m+2 and w<=n+2:
                        out[h,u,w] += v
            state = out
        return {(u,w):v for (_,u,w),v in state.items()}
    denom = graph(0)
    numer = graph((1<<index[0,0]) ^ (1<<index[m,n]))
    coeff = {}
    for u,w in product(range(m+3),range(n+3)):
        coeff[u,w] = numer.get((u,w),0)-sum(v*coeff.get((u-i,w-j),0)
            for (i,j),v in denom.items() if (i or j) and i<=u and j<=w)
    return sum(v*coeff.get((2*m+2-i,2*n+2-j),0) for (i,j),v in coeff.items())


if __name__ == "__main__":
    for m,n in [(0,0),(1,0),(1,1),(2,1),(2,2),(3,1)]:
        simple, loss = mixed(1,m,n)
        actual = planar_square(m,n)
        assert simple-loss == actual, (m,n,simple,loss,actual)
        print(m,n,simple,loss,actual)
