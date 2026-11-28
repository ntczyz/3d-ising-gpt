"""Independent spin-graph loop expansion and two nonintersecting walkers."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb


def walkers(d):
    paths = {(0,2):1}
    for _ in range(2*d-2):
        nxt = Counter()
        for (a,b),v in paths.items():
            for x in (a-1,a+1):
                for y in (b-1,b+1):
                    if x < y:
                        nxt[x,y] += v
        paths = nxt
    return sum((1 if (x//2)%2==0 else -1)*v for (x,y),v in paths.items() if y==x+2)


def graph(width,height,depth,sign,second_seam=2):
    edges = []
    m = width*height
    b = m
    for i in range(width):
        for j in range(height):
            copies = 1 + (-1)**j*({0:1,second_seam:sign}.get(i,0))
            for _ in range(copies):
                edges.extend((b, ((i+x)%width)*height+(j+y)%height)
                             for x in (0,1) for y in (0,1))
                b += 1
    assert b==2*m
    adj = [set() for _ in range(b*depth)]
    for t in range(depth):
        links = [(u+t*b,v+t*b) for u,v in edges]
        if t:
            links.extend((u+(t-1)*b,u+t*b) for u in range(b))
        for u,v in links:
            adj[u].add(v)
            adj[v].add(u)
    return adj


def twice_log_coefficients(adj):
    # Through order eight the only multiply decomposable eight-edge union
    # of edge-disjoint squares is a K2,4 (three decompositions).
    squares = []
    counts = Counter()
    for root,neighbors in enumerate(adj):
        allowed = {v for v in neighbors if v>root}
        def visit(path, used):
            end = path[-1]
            n = len(path)
            if n in (4,6,8) and end in allowed and path[1]<end:
                counts[n] += 1
                if n==4:
                    squares.append(path)
            if n==8:
                return
            for v in adj[end]:
                if v>root and v not in used:
                    visit(path+(v,),used|{v})
        for v in allowed:
            visit((root,v),{root,v})
    by_edge = defaultdict(list)
    for i,sq in enumerate(squares):
        for a,b in zip(sq,sq[1:]+sq[:1]):
            by_edge[min(a,b),max(a,b)].append(i)
    shared = {p for group in by_edge.values() for p in combinations(group,2)}
    theta = sum(comb(len(a&b),4) for a,b in combinations(adj,2))
    return (2*counts[4],2*counts[6],2*counts[8]-counts[4]-2*len(shared)-4*theta)


if __name__=='__main__':
    for d in range(1,31):
        assert walkers(d) == comb(2*d-2,d-1)//d
    for depth in (1,2):
        plus,minus = [twice_log_coefficients(graph(6,8,depth,s)) for s in (1,-1)]
        diff = [(x-y)//2 for x,y in zip(plus,minus)]
        assert diff == [0,0,16*depth]
        print('layers',depth,'twice log coefficients',plus,minus,'difference',diff)
