"""Direct integer row summation with an exact inverse check. Float estimates are labelled."""
from fractions import Fraction as F
from itertools import product
from math import prod, sqrt
from pathlib import Path
import json
import numpy as np


def check(w, n, a, b, cycle=False):
    edges = [(i, i+1) for i in range(w-1)] + ([(w-1, 0)] if cycle else [])
    assert all((i+j) % 2 for i,j in edges)
    t = F(a,b)
    x = range(2**w)
    lines = list(product(x, repeat=n))
    size = len(lines)
    def s(u, i):
        return 1 - 2*((u >> i) & 1)
    def V(u, v):
        return prod(b + a*s(u,i)*s(v,i) for i in range(w))
    def D(u):
        return prod(b + a*s(u,i)*s(u,j) for i,j in edges)
    row = [np.array([[prod(D(v[k])*V(u[k],v[k])*V(c if k==0 else v[k-1],v[k])
                           for k in range(n)) for v in lines] for u in lines],dtype=object)
           for c in x]
    C = np.ones((size,1),dtype=object)
    for k in range(n):
        C = np.column_stack([M @ C for M in row])
    assert np.array_equal(C,C.T)
    scale = (b**len(edges)*(2*b)**(2*w))**(n*n)
    rho = t**(w*n*(n+1)) * (1-t*t)**(len(edges)*n*n) * ((1-t*t)/4)**(w*n*(n-1))
    r = rho*scale**2
    assert r.denominator == 1
    r = r.numerator
    mask = [sum(1 << i for i in range(w) if (i+j)%2) for j in range(n)]
    perm = [lines.index(tuple(a^b for a,b in zip(line,mask))) for line in lines]
    sign = np.array([(-1)**sum(y.bit_count() for y in line) for line in lines],dtype=object)
    flipped = C[np.ix_(perm,perm)] * np.outer(sign,sign)
    assert np.array_equal(C @ flipped,r*np.eye(size,dtype=object))
    C2 = C@C
    u = np.trace(C2) - size*r
    v = np.sum(C2*C2) - 4*r*np.trace(C2) + 3*size*r*r
    assert u>0 and v>0 and u*u >= v
    # kappa = lambda^2 + rho^2/lambda^2 - 2*rho, in the unscaled units.
    def solve(k):
        return sqrt((k+2*float(rho)+sqrt(k*(k+4*float(rho))))/2)
    lo,hi = solve(float(F(v,u*scale**2))),solve(sqrt(float(F(v,scale**4))))
    pf = float(np.linalg.eigvalsh(np.asarray(C/scale,dtype=float))[-1])
    assert lo*(1-1e-12) <= pf <= hi*(1+1e-12)
    return dict(width=w,n=n,t=str(t),cycle=cycle,size=size,inverse_exact=True,
                kappa_lower=str(F(v,u*scale**2)),kappa_upper_squared=str(F(v,scale**4)),
                pf_lower_float=lo,pf_float=pf,pf_upper_float=hi)


if __name__ == "__main__":
    rows = [check(w,n,a,b,c) for w,n,c in [(1,1,False),(1,5,False),(2,3,False),
                                             (3,2,False),(4,1,True)]
            for a,b in [(1,5),(2,3)]]
    Path(__file__).with_suffix(".json").write_text(json.dumps(rows,indent=2)+"\n",
                                                    encoding="utf-8")
    for d in rows:
        print(*(d[k] for k in ["width","n","t","pf_lower_float","pf_float","pf_upper_float"]))

