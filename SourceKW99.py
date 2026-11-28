"""Exact six-source Kac-Ward updates on a finite free planar rectangle."""
from fractions import Fraction
from functools import reduce
from operator import xor, mul
from sympy import Matrix, eye, Rational, diag


def grid(w,h):
    return [(i+w*j,i+w*j+dx+w*dy,k) for j in range(h) for i in range(w)
            for dx,dy,k in [(1,0,0),(0,1,1)] if i+dx<w and j+dy<h]


def kernel(edges,weights):
    arcs = [(s,t,d,e) for e,(i,j,k) in enumerate(edges)
            for s,t,d in [(i,j,k),(j,i,k+2)]]
    n = len(arcs)
    # Diagonal conjugation removes the half-angle phases. A turn across
    # the angle branch cut has sign -1; backtracking is forbidden.
    return Matrix(n,n,lambda u,v: int(u==v) -
                  (weights[arcs[v][3]] * (-1 if abs(arcs[u][2]-arcs[v][2])>2 else 1)
                   if arcs[u][1]==arcs[v][0] and arcs[u][0]!=arcs[v][1] else 0))


def check(w,h,x,y,string):
    es = grid(w,h)
    weights = [Rational(x) if k==0 else Rational(y) for _,_,k in es]
    boundary = [(1<<i)^(1<<j) for i,j,_ in es]
    source = reduce(xor,(boundary[e] for e in string),0)
    assert source.bit_count()==6
    kw = kernel(es,weights)
    changed = weights.copy()
    for e in string:
        changed[e] = 1/changed[e]
    cut = kernel(es,changed)-kw
    js = [2*e+j for e in sorted(string) for j in range(2)]
    # Delta = Delta[:,J] I[J,:]. Use only the selected rows of K^{-1}.
    inv = kw.inv()
    small = eye(len(js)) + inv[js,:]*cut[:,js]
    # The non-backtracking transition matrix is I-K. Its column
    # on each directed string edge is multiplied by x_e^-2.
    scale = diag(*(weights[j//2]**-2-1 for j in js))
    assert small == eye(len(js))-(inv[js,js]-eye(len(js)))*scale
    factor = reduce(mul,(weights[e] for e in string),1)
    # Direct finite spin summation independently gives the pure-spin observable.
    norm = obs = 0
    for mask in range(1<<(w*h)):
        weight = reduce(mul, (1+t*(-1)**((mask&b).bit_count())
                             for t,b in zip(weights,boundary)),1)
        norm += weight
        obs += weight*(-1)**((mask&source).bit_count())
    assert factor**2*small.det() == (obs/norm)**2
    assert obs>=0 and norm>0
    return source,obs/norm,len(js)


if __name__ == "__main__":
    x,y = Fraction(5,23),Fraction(1,3)
    p = {e for e,(_,_,d) in enumerate(grid(3,2)) if d==1}
    s,c,rank = check(3,2,x,y,p)
    assert c == (y**3 + 2*x*x*y + x**4*y)/(1+2*x*x*y*y+x**4*y*y)
    print("2x3 anisotropic", s,c,rank)
    # Includes the central vertex of 3x3, so the cofacial spin rule does
    # not apply in this embedding. Deform by a plaquette to test invariance.
    es = grid(3,3)
    index = {(i,j):e for e,(i,j,k) in enumerate(es)}
    p = {index[i,j] for i,j in [(0,1),(3,4),(7,8)]}
    cycle = {index[i,j] for i,j in [(0,1),(0,3),(1,4),(3,4)]}
    a = check(3,3,x,y,p)
    b = check(3,3,x,y,p^cycle)
    assert a[:2]==b[:2]
    print("3x3 interior; two different cuts",a,b)
