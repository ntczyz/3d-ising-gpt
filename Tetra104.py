"""Infinite cubic lattice edge sets at the first two admissible orders."""
from itertools import product

sites = ((0,0,0),(1,1,0),(1,0,1),(0,1,1))
steps = [(a,b,c) for a,b,c in product((-1,0,1),repeat=3) if abs(a)+abs(b)+abs(c)==1]


def paths(start,end,length):
    def visit(v,seen,edges):
        if len(edges) == length:
            if v == end:
                yield frozenset(edges)
            return
        for step in steps:
            w = tuple(a+b for a,b in zip(v,step))
            if w in seen or sum(abs(a-b) for a,b in zip(w,end)) > length-len(edges)-1:
                continue
            yield from visit(w, seen | {w}, edges+[tuple(sorted((v,w)))])
    return list(visit(start,{start},[]))


def four(degree):
    graphs = set()
    for j in (1,2,3):
        a,b = (sites[k] for k in (1,2,3) if k != j)
        for k in range(2,degree-1,2):
            for p in paths(sites[0],sites[j],k):
                for q in paths(a,b,degree-k):
                    if p.isdisjoint(q):
                        graphs.add(p|q)
    return len(graphs)


if __name__ == "__main__":
    print("pair", [len(paths(sites[0],sites[1],k)) for k in (2,4)])
    print("tetrahedron", [four(k) for k in (4,6)])
