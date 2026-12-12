"""Exact history-square comparisons and numeric tests with the principal boundary."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import numpy as np


def sign(x):
    return (-1)**(x.bit_count() % 2)


def data(W, L, a, b):
    X = range(2**W)
    lines = [list(product(X, repeat=i)) for i in range(L+2)]
    V = np.array([[prod(b+a*sign((x^y) & 1 << i) for i in range(W))
                   for y in X] for x in X], dtype=object)
    D = np.array([prod(b+a*sign(x & (3 << i)) for i in range(W-1))
                  for x in X], dtype=object)
    return X, lines, V, D


def physical(lines, V, D, m):
    def time(x, y):
        return prod(V[a,b] for a,b in zip(x,y))
    def intra(x):
        return prod(D[a] for a in x) * prod(V[a,b] for a,b in zip(x,x[1:]))
    return np.array([[time(x,y)*intra(y) for y in lines[m]] for x in lines[m]], dtype=V.dtype)


def histories(X, lines, V, D, L, h):
    M = physical(lines,V,D,L)
    A = [M * [D[b]*V[b,y[0]] for y in lines[L]] for b in X]
    def column(word):
        v = np.array([h[(word[-1],)+y] for y in lines[L]], dtype=M.dtype)
        for b in reversed(word):
            v = A[b] @ v
        return v
    return np.column_stack([column(word) for word in lines[L]])


def grid(lines, X, V, D, m, n, u, v, h):
    acc = 0
    for z in product(lines[m], repeat=n):
        val = h[(v[-1],)+z[-1]]
        for i, j in product(range(n), range(m)):
            x = z[i][j]
            val *= D[x] * V[z[i-1][j] if i else u[j],x] * V[z[i][j-1] if j else v[i],x]
        acc += val
    return acc


def triangle(X, lines, V, D, n, h):
    # Independent direct construction. At row i, attach every interior point
    # to its left neighbour and to the point above it, then the right endpoint.
    @lru_cache(None)
    def half(u, v):
        if len(u) == 1:
            return {(u[0],v[0]): V[u[0],v[0]]}
        prefix = half(u[:-1],v[:-1])
        out = {}
        for middle in lines[len(u)-1]:
            row = (u[-1],)+middle+(v[-1],)
            scale = prod(D[x] for x in middle)*prod(V[i,j] for i,j in zip(row,row[1:]))
            out[row] = scale*sum(value*prod(V[i,j] for i,j in zip(old[1:],middle))
                                 for old,value in prefix.items())
        return out
    return np.array([[sum(h[row]*v for row,v in half(a,d).items())
                      for d in lines[n]] for a in lines[n]], dtype=V.dtype)


def strip_formula(X, lines, V, D, L, h):
    # Eliminate 2 layers via the proposed recursion, independently of triangle().
    @lru_cache(None)
    def recurse(a, d, s, left, right):
        if not a:
            return terminal(left, right, (s,))
        if len(a) == 1:
            return V[a[0],d[0]] * terminal(left, right, (a[0],d[0]))
        return V[a[0],d[0]] * sum(
            prod(V[i,j]*D[j]*V[k,j] for i,j,k in zip(a[1:-1],y,(d[0],)+y)) *
            recurse(y,d[1:-1],d[0],(a[-1],)+left,(d[-1],)+right)
            for y in lines[len(a)-2])
    @lru_cache(None)
    def terminal(left, right, u):
        if not left:
            return h[u]
        b, e = left[0],right[0]
        def one(x):
            stripe = (b,)+x+(e,)
            return (prod(D[j] for j in x)*prod(V[i,j] for i,j in zip(stripe,stripe[1:]))*
                    prod(V[i,j] for i,j in zip(u,x))*terminal(left[1:],right[1:],stripe))
        return sum(one(x) for x in lines[len(u)])
    return np.array([[recurse(a,d,0,(),()) for d in lines[L]] for a in lines[L]],dtype=V.dtype)


def rank_mod(A, prime=1000000007):
    M = [[int(x % prime) for x in row] for row in A]
    rank = 0
    for j in range(len(M[0])):
        k = next((i for i in range(rank,len(M)) if M[i][j]),None)
        if k is None:
            continue
        M[rank], M[k] = M[k],M[rank]
        inv = pow(M[rank][j], -1, prime)
        for i in range(rank+1,len(M)):
            coef = M[i][j]*inv % prime
            M[i] = [(a-coef*b) % prime for a,b in zip(M[i],M[rank])]
        rank += 1
    return rank


def exact(W,L,a,b,brute):
    X, lines, V, D = data(W,L,a,b)
    shape = (len(X),)*(L+1)
    h = np.ones(shape,dtype=object)
    Z = physical(lines,V,D,L+1)
    free = triangle(X,lines,V,D,L,h)
    assert np.array_equal(free,strip_formula(X,lines,V,D,L,h))
    entries = []
    for power in [0,1,2,3]:
        if power:
            h = (Z @ h.ravel()).reshape(shape)
        R = histories(X,lines,V,D,L,h)
        lower = triangle(X,lines,V,D,L,h)
        assert np.array_equal(lower,strip_formula(X,lines,V,D,L,h))
        weights = [prod(D[x] for x in d) for d in lines[L]]
        contracted = (free * weights) @ lower.T
        assert np.array_equal(R,contracted * weights)
        if power == 0:
            assert np.array_equal(contracted,contracted.T)
        if brute:
            raw = np.array([[grid(lines,X,V,D,L,L,u,v,h) for v in lines[L]]
                            for u in lines[L]],dtype=object)
            assert np.array_equal(raw,contracted)
        rank = rank_mod(R)
        assert rank == len(R)
        entries.append(dict(terminal_power=power, modular_rank=rank,
                            sha256=sha256(str(R.tolist()).encode()).hexdigest()))
    return dict(W=W,L=L,t=str(F(a,b)),brute_grid=brute,exact=entries)


def numeric(W,L,t):
    X, lines, V, D = data(W,L,t,1.)
    V = np.array(V,dtype=float)/2**W
    D = np.array(D,dtype=float)
    Z = physical(lines,V,D,L+1)
    # Similarity transform to a symmetric matrix for the independent PF calculation.
    diagonal = np.sqrt(Z.diagonal())
    T = Z * (diagonal[:,None]/diagonal[None,:])
    lam, U = np.linalg.eigh(T)
    h = abs(U[:,-1])/diagonal
    h /= h.max()
    residual = max(abs(Z@h - lam[-1]*h))/lam[-1]
    assert residual < 1.e-11
    h = h.reshape((len(X),)*(L+1))
    p = (L+1)//2
    blocks = [np.array([[h[x+c+y[::-1]] for y in lines[p]] for x in lines[p]])
              for c in lines[L+1-2*p]]
    skew = max(np.max(abs(B-B.T)) for B in blocks)
    min_eigen = min(np.linalg.eigvalsh((B+B.T)/2)[0] for B in blocks)
    R = histories(X,lines,V,D,L,h)
    singular = np.linalg.svd(R,compute_uv=False)
    return dict(W=W,L=L,t=t,pf_residual=float(residual),reflection_skew=float(skew),
                reflection_min_eigen=float(min_eigen),rank=int(np.linalg.matrix_rank(R)),
                dimension=len(R),sigma_ratio=float(singular[-1]/singular[0]))


def main():
    tests = [exact(W,L,2,5,brute) for W,L,brute in [(1,1,True),(1,2,True),(1,3,True),
             (1,4,False),(1,5,False),(2,1,True),(2,2,True),(2,3,False)]]
    numeric_tests = [numeric(W,L,t) for W,L in [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),
                     (2,1),(2,2),(2,3),(3,1),(3,2)] for t in [.25,.5,.7]]
    report = dict(exact=tests, modulus=1000000007, principal=numeric_tests,
                  full_numeric=sum(t["rank"] == t["dimension"] for t in numeric_tests))
    print(len(tests),len(numeric_tests),report["full_numeric"])
    print([t for t in numeric_tests if t["rank"]<t["dimension"] or t["reflection_min_eigen"]<=0])
    Path(__file__).with_suffix(".json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")


if __name__ == "__main__":
    main()
