"""Exact marked-sector checks against full plane transfer in Cartesian order."""
from itertools import product
from math import prod
from pathlib import Path
import json
import sys
sys.dont_write_bytecode = True
from Bridge156Check import cut_table, strip_edges, factors


def bit(kind,value,expected):
    return (1-2*value) if kind=='spin' else int(value==expected)


def whole(W,n,F,a,b,A,kind):
    L = 2*n+1
    bits = W*L
    d = cut_table(bits,strip_edges(W,L,F),a,b)
    v = [1]*len(d)
    for i in range(-n,n+1):
        if i != -n:
            for j in range(bits):
                h = 1 << j
                for k in range(len(v)):
                    if not (k & h):
                        x,y = v[k],v[k+h]
                        v[k],v[k+h] = (b+a)*x+(b-a)*y,(b-a)*x+(b+a)*y
        terms = [(W*(j+n)+l,c) for (s,j,l),c in A.items() if s==i]
        v = [x*y*prod(bit(kind,(k>>h)&1,c) for h,c in terms)
             for k,(x,y) in enumerate(zip(v,d))]
    return sum(v)


def matmul(X,Y):
    columns = list(zip(*Y))
    return [[sum(x*y for x,y in zip(row,col)) for col in columns] for row in X]


def quadrants(W,n,F,a,b,A,kind):
    X = range(1<<W)
    d = cut_table(W,F,a,b)
    contact = factors(W,a,b)
    V = [[contact[(i^j).bit_count()] for j in X] for i in X]
    rays = list(product(X,repeat=n))
    def wire(c,u):
        return prod(d[y]*V[x][y] for x,y in zip((c,)+u,u))
    def mark(i,j,c):
        return prod(bit(kind,(c>>k)&1,A[i,j,k]) for k in range(W) if (i,j,k) in A)
    wires = [[wire(c,u) for u in rays] for c in X]
    links = [[prod(V[x][y] for x,y in zip(u,v)) for v in rays] for u in rays]
    def sector(s,t):
        # Build entries with the true horizontal ray as row index.
        am = [prod(mark(0,t*j,x) if s==t else mark(s*j,0,x)
                   for j,x in enumerate(u,1)) for u in rays]
        cols = []
        for v in rays:
            col = [1]*len(rays)
            for i in reversed(range(1,n+1)):
                obs = [prod(mark(s*i,t*j,x) for j,x in enumerate(u,1)) for u in rays]
                state = [x*y*z for x,y,z in zip(col,obs,wires[v[i-1]])]
                col = [sum(x*y for x,y in zip(row,state)) for row in links]
            cols.append(col)
        matrix = list(zip(*cols)) if s==t else cols
        return [[k*x for x in row] for k,row in zip(am,matrix)]
    sectors = [sector(s,t) for s,t in [(-1,-1),(-1,1),(1,1),(1,-1)]]
    ans = 0
    for c in X:
        M,N,P,Q = [[[k*x for x in row] for k,row in zip(wires[c],S)] for S in sectors]
        Y,Z = matmul(M,N),matmul(P,Q)
        tr = sum(x*y for row,col in zip(Y,zip(*Z)) for x,y in zip(row,col))
        ans += d[c]*mark(0,0,c)*tr
    return ans


def main():
    report = []
    for W,n in [(1,1),(1,2),(1,3),(2,1),(2,2),(3,1),(3,2)]:
        F = [(i,i+1) for i in range(W-1)]
        points = [(0,0,0),(0,-1,W-1),(-n,0,0),(0,n,W-1),(1,0,0),
                  (-1,-n,0),(-n,1,W-1),(n,1,0),(1,-n,W-1)]
        for kind,size in [('spin',8),('spin',9),('match',9),('match',6)]:
            A = {q:((i+1)//2)%2 for i,q in enumerate(points[:size])}
            val = whole(W,n,F,2,5,A,kind)
            assert val == quadrants(W,n,F,2,5,A,kind)
            assert (val==0) == (kind=='spin' and size%2==1)
            report.append(dict(W=W,n=n,mode=kind,t='2/5',sites=[q+(c,) for q,c in A.items()],
                               marked_numerator=val))
    print(len(report))
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')


if __name__ == '__main__':
    main()
