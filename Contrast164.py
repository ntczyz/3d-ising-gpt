"""Exact checks of first-fold conditional weights in free 3D boxes. Standard library."""
from fractions import Fraction
from itertools import product
import json
from math import prod
from pathlib import Path


def half_box(dims):
    sites = list(product(*map(range, dims)))
    slot = {z:i for i,z in enumerate(sites)}
    edges = []
    for x in sites:
        for j in range(3):
            y = list(x)
            y[j] += 1
            if tuple(y) in slot:
                edges.append((slot[x], slot[tuple(y)]))
    return sites, edges


def packing(dims):
    sites, edges = half_box(dims)
    anchors = list(product(*(range((n+2)//d) for n,d in zip(dims, (3,4,4)))))
    squares = {}
    for s,(i,j,k) in enumerate(anchors):
        for a,b in product(range(2),repeat=2):
            squares[3*i,4*j+a,4*k+b] = (s,a,b)
    assert len(squares) == 4*len(anchors)
    assert set(squares).issubset(sites)
    touched = set()
    pairs = 0
    for i,j in edges:
        x,y = sites[i],sites[j]
        if x in squares and y in squares:
            assert squares[x][0] == squares[y][0]
            assert sum(squares[x][1:])==1 or sum(squares[y][1:])==1
            pairs += 1
        elif x in squares or y in squares:
            z = x if y in squares else y
            assert z not in touched
            touched.add(z)
        else:
            assert (sum(x)-sum(y)) % 2
    assert pairs == 4*len(anchors)
    return sites, edges, squares, len(anchors)


def rank(A):
    B = [r[:] for r in A]
    n = len(B)
    for k in range(n):
        p = next((j for j in range(k,n) if B[j][k]),None)
        if p is None:
            return k
        B[k],B[p] = B[p],B[k]
        for j in range(k+1,n):
            r = B[j][k]/B[k][k]
            for i in range(k,n):
                B[j][i] -= r*B[k][i]
    return n


def check_packed(dims,p,q):
    sites, edges, squares, m = packing(dims)
    n = len(sites)
    u = Fraction(2*p*q,p*p+q*q)
    assert n<=16
    seam = [i for i,x in enumerate(sites) if x[0]+1==dims[0]]
    # Unfolded single-copy plane weights, indexed by the entire hidden spin configuration.
    W = [prod(q-p if ((x>>i)^(x>>j))&1 else q+p for i,j in edges) for x in range(1<<n)]
    A = []
    for l in range(1<<m):
        row = []
        for r in range(1<<m):
            a = 0
            for i,x in enumerate(sites):
                if x in squares:
                    s,h,k = squares[x]
                    b = ((l if h==0 else r)>>s)&1 if h==k else 0
                else:
                    b = sum(x)%2
                a |= b<<i
            seam_weight = prod(q-p if (a>>i)&1 else q+p for i in seam)
            physical = seam_weight*sum(w*W[x^a] for x,w in enumerate(W))
            scalar = (1<<n)*seam_weight*prod(
                q*q-p*p if ((a>>i)^(a>>j))&1 else q*q+p*p for i,j in edges)
            entry = Fraction(physical,scalar)
            assert entry == (1+u**4)**(m-(l|r).bit_count())
            row.append(entry)
        A.append(row)
    got = rank(A)
    assert got==(1<<m) if p else got==1
    return dict(half=dims,m=m,t=f"{p}/{q}",rank=got,hidden_per_entry=1<<n)


def check_strip(k,p,q):
    u = Fraction(2*p*q,p*p+q*q)
    cols = list(product([1,-1], repeat=3))
    length = 2*k+3
    for z in product([1,-1],repeat=k):
        a = [(1,1,1)] + [(z[j//2-1] if j%2==0 else 1,-1,1)
                          for j in range(1,length-1)] + [(1,1,1)]
        # Enumerate 8-by-8 hidden-column transitions with both physical halves present.
        F = {}
        scalar = 1
        for j,col in enumerate(a):
            seam = prod(q+p*v for v in col)
            vert = [col[i]*col[i+1] for i in range(2)]
            horiz = [a[j-1][i]*col[i] for i in range(3)] if j else []
            scalar *= 8*seam*prod(q*q+p*p*t for t in vert+horiz)
            G = {}
            for y in cols:
                V = seam*prod((q+p*y[i]*y[i+1])*(q+p*y[i]*y[i+1]*t)
                              for i,t in enumerate(vert))
                H = sum(w*prod((q+p*x[i]*y[i])*(q+p*x[i]*y[i]*t)
                               for i,t in enumerate(horiz)) for x,w in F.items()) if j else 1
                G[y] = V*H
            F = G
        assert Fraction(sum(F.values()),scalar)==(1+u**(4*k+8) if min(z)>0 else 1)
    return dict(k=k,t=f"{p}/{q}",entries=1<<k)


def main():
    temps = [(1,3),(-2,5),(0,1)]
    info = {
        "squares":[check_packed(d,p,q) for d in [(1,2,2),(1,2,6),(4,2,2)] for p,q in temps],
        "strips":[check_strip(k,p,q) for k in [1,2,3,4,7] for p,q in temps],
        "geometry":[dict(L=L,m=packing((L//2,L,L))[3]) for L in [2,4,8,16,32,64]],
    }
    Path(__file__).with_suffix(".json").write_text(json.dumps(info,indent=2)+"\n",encoding="utf-8")
    print("packed entries",sum(4**r["m"] for r in info["squares"]))
    print("strip entries",sum(r["entries"] for r in info["strips"]))
    print(info["geometry"])


if __name__=="__main__":
    main()
