"""Upper bound on the dimension of degree-d polynomial commuting matrices.

At each interpolation node a modular cyclic-vector certificate makes the
commutant a space of polynomials in A(t_i). The extra nodes use necessary
commutator constraints on test vectors only.
"""
import sys
sys.dont_write_bytecode = True
from Bridge159Common import matrix,rank,krylov,P,I64,natural
from pathlib import Path
import numpy as np
import json
from functools import lru_cache


def seed(N,j):
    i = np.arange(1,N+1,dtype=I64)
    x = (i**3+321*i+77)%P
    for k in range(j):
        x = (x*x+31+503*k)%P
    return x


@lru_cache(None)
def node(n,c,k):
    return matrix(n,1,k+3,c)


@lru_cache(None)
def cyclic(n,c,k):
    A = node(n,c,k)
    return rank(krylov(A,seed(len(A),0)))==len(A)


def lagrange(nodes,k):
    # t_i=1/(nodes[i]+3), t*=1/(k+3).
    ts = [pow(r+3,-1,P) for r in nodes]
    t = pow(k+3,-1,P)
    vals=[]
    for a in ts:
        value=1
        for b in ts:
            if a!=b:
                value=value*(t-b)*pow(a-b,-1,P)%P
        vals.append(value)
    return vals


@lru_cache(None)
def test(n,c,i,k,j):
    A = node(n,c,i)
    H = node(n,c,k)
    x = seed(len(A),j)
    return (krylov(A,H@x%P)-H@krylov(A,x))%P


def run(n,c,d,limit=10):
    known = natural(n,c,node(n,c,0),node(n,c,1))
    N = 8**n
    nodes=[]
    for i in range(3*d+12):
        if cyclic(n,c,i):
            nodes.append(i)
        if len(nodes)==d+1:
            break
    if len(nodes)<d+1:
        return dict(n=n,c=c,d=d,error="noncyclic node",nodes=nodes)
    full = (N-known)*(d+1)
    rows = []
    extra = 0
    for j in range((d+1)*2+limit):
        k = max(nodes)+1+j
        coeff = lagrange(nodes,k)
        rows.append(np.hstack([test(n,c,i,k,j%5)*a%P for i,a in zip(nodes,coeff)]))
        if len(rows)*N<full:
            continue
        if len(rows)<d+2 or ((len(rows)-d-2)%3 and j<(d+1)*2+limit-1):
            continue
        r = rank(np.vstack(rows))
        extra = full-r
        assert extra>=0
        if extra == 0:
            break
    return dict(n=n,c=c,d=d,nodes=nodes,tests=j+1,dim_const=known,
                upper=(d+1)*N-r,extra=extra)


if __name__=='__main__':
    data=[]
    for n,d in [(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(2,6)]:
        for c in [None,0,1,2]:
            z=run(n,c,d)
            print(z,flush=True)
            data.append(z)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
