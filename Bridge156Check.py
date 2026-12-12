"""Independent integer checks of the fixed-center corner formula, free edges."""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import json


def factors(count, a, b):
    return [(b+a)**(count-k)*(b-a)**k for k in range(count+1)]


def cut_table(bits, edges, a, b):
    table = factors(len(edges),a,b)
    masks = [(1 << i) | (1 << j) for i,j in edges]
    return [table[sum((x & mask).bit_count() == 1 for mask in masks)]
            for x in range(1 << bits)]


def strip_edges(W,L,F):
    return [(k*W+i,k*W+j) for k in range(L) for i,j in F] + [
        (i,i+W) for i in range((L-1)*W)]


def brute(W,n,F,a,b):
    """Every spin assignment on the complete box, no rays or transfer."""
    L = 2*n+1
    edges = strip_edges(W,L,F)
    whole = [(i+k*W*L,j+k*W*L) for k in range(L) for i,j in edges] + [
        (i,i+W*L) for i in range((L-1)*W*L)]
    z = [0]*(1 << W)
    for p,weight in enumerate(cut_table(W*L*L,whole,a,b)):
        z[(p >> (W*n*(L+1))) % len(z)] += weight
    return z


def planar(W,n,F,a,b):
    """Sweep through complete Cartesian slabs. Sum the two ends at the center."""
    L = 2*n+1
    bits = W*L
    d = cut_table(bits,strip_edges(W,L,F),a,b)
    v = d[:]
    # Each plain vertical step is an independent binary sum at each site.
    for _ in range(n):
        for j in range(bits):
            h = 1 << j
            for i in range(len(v)):
                if not (i & h):
                    x, y = v[i], v[i+h]
                    v[i],v[i+h] = (b+a)*x+(b-a)*y, (b-a)*x+(b+a)*y
        v = [x*y for x,y in zip(v,d)]
    z = [0]*(1 << W)
    for i,x in enumerate(v):
        assert x % d[i] == 0
        z[(i >> (n*W)) % len(z)] += x*(x // d[i])
    return z


def corners(W,n,F,a,b):
    """One quadrant with two adjacent rays. We keep all denominators cleared."""
    X = range(1 << W)
    d = cut_table(W,F,a,b)
    contact = factors(W,a,b)
    V = [[contact[(i ^ j).bit_count()] for j in X] for i in X]
    rays = list(product(X,repeat=n))
    def wire(c,u):
        return prod(d[y]*V[x][y] for x,y in zip((c,)+u,u))
    def beam(u,v):
        return prod(V[x][y] for x,y in zip(u,v))
    links = [[beam(u,v) for v in rays] for u in rays]
    wires = [[wire(c,u) for u in rays] for c in X]
    # Insert the boundary letters at arrival, starting from the last one.
    columns = {():[1]*len(rays)}
    for _ in range(n):
        new = {}
        for tail,col in columns.items():
            for c in X:
                marked = [x*y for x,y in zip(wires[c],col)]
                new[(c,)+tail] = [sum(x*y for x,y in zip(row,marked)) for row in links]
        columns = new
    square = [columns[u] for u in rays]
    assert square == list(map(list,zip(*square)))
    z = []
    for c in X:
        M = [[k*x for x in row] for k,row in zip(wires[c],square)]
        cols = list(zip(*M))
        M2 = [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in M]
        z.append(d[c]*sum(x*y for row,col in zip(M2,zip(*M2)) for x,y in zip(row,col)))
    return z


def case(W,n,a,b,triangle=False):
    F = [(i,i+1) for i in range(W-1)]
    if triangle:
        assert W == 3
        F += [(2,0)]
    L = 2*n+1
    z = planar(W,n,F,a,b)
    assert corners(W,n,F,a,b) == z
    assert z == z[::-1]
    direct = W*L*L <= 18
    if direct:
        assert brute(W,n,F,a,b) == z
    internal = len(F)*L**2
    contact = 4*n*L*W
    den = b**internal*(2*b)**contact
    return dict(t=str(Fraction(a,b)),W=W,n=n,L=L,F=F,within=internal,across=contact,
                brute=direct,common_denominator=den,mass_numerators=z,
                center_probabilities=[str(Fraction(m,sum(z))) for m in z])


def main():
    boxes = [(1,n) for n in range(5)] + [(2,n) for n in range(4)] + [
        (3,0),(3,1),(3,2)]
    report = [case(W,n,a,b) for W,n in boxes for a,b in [(1,4),(2,5)]]
    report += [case(3,n,2,5,True) for n in [1,2]]
    print(len(report),sum(r['brute'] for r in report),sum(len(r['mass_numerators']) for r in report))
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')


if __name__ == '__main__':
    main()
