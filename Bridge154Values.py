"""Floating-point illustration of direct marked Ising correlations at fixed R=2."""
from pathlib import Path
import json
import math
import numpy as np
from Bridge154Check import marks, spin


def triangle(X, t, m):
    row = np.array([t**a * X for a in range(m+1)])
    for _ in range(m):
        A, B = row[:-1], row[1:]
        L = (A-B)/2
        row = (A+B)/2 + L @ L
    return row[0]


def reduced(X, t, m, n):
    Y = triangle(X, t, m)
    for _ in range(n):
        Y = Y[::2,::2] + Y[::2,1::2] @ Y[1::2,::2]
    return Y


def root(T, t, m, n):
    # No eigenvalue is used by the bisection or the marked calculation.
    lo = 0.
    hi = 1./max(T.sum(axis=1))
    def value(z):
        with np.errstate(over="ignore", invalid="ignore"):
            h = reduced(z*T, t, m, n).item()
        return h if math.isfinite(h) else math.inf
    for _ in range(60):
        if value(hi) >= 1:
            break
        hi *= 2
    assert value(lo) < 1 <= value(hi)
    for _ in range(70):
        mid = (lo+hi)/2
        if value(mid) < 1:
            lo = mid
        else:
            hi = mid
    return min([lo, hi], key=lambda z: abs(value(z)-1))


def estimate(T, t, m, n, masks):
    z = root(T,t,m,n)
    unit = np.block([[T,T],[0*T,T]])
    b = reduced(z*unit,t,m,n)
    M = reduced(z*marks(T, masks),t,m,n)
    v = M[0].copy()
    v[0] = 0
    for _ in range(len(masks)-1):
        v = v @ M
    assert abs(M[0,0]-1)<1e-7 and abs(b[0,0]-1)<1e-7 and b[0,1]>0
    return dict(m=m, y=z, test_residual=float(abs(b[0,0]-1)),
                expected_length=float(b[0,1]), moment=float(v[-1]/b[0,1]))


def model(K, n, edges, masks):
    t = math.tanh(K)
    states = range(1 << n)
    h = np.array([math.exp(K * sum(spin(x,(1<<i)|(1<<j)) for i,j in edges)/2) for x in states])
    T = np.array([[h[x]*h[y]*math.prod((1+t*spin(x^y,1<<i))/2 for i in range(n))
                   for x in states] for y in states])
    approx = [estimate(T,t,m,n,masks) for m in [0,2,4,8,12,16,20,24,32,40]]
    eigen, V = np.linalg.eigh(T)
    u = V[:,-1]
    v = u.copy()
    for mask in masks:
        v = (v*[spin(x,mask) for x in states]) @ (T/eigen[-1])
    exact = float(v @ u)
    for a in approx:
        a["absolute_error"] = abs(a["moment"] - exact)
    assert approx[-1]["absolute_error"] < 1.e-4
    return dict(K=K,t=t,n=n,edges=edges,masks=masks,reference=exact,values=approx)


if __name__ == "__main__":
    outputs = [model(.25,2,[(0,1)],[1,0,3,2]),model(.35,3,[(0,1),(1,2)],[1,0,2,0,4,1])]
    for a in outputs:
        print(a["reference"], [round(v["moment"],10) for v in a["values"]])
    Path(__file__).with_suffix(".json").write_text(json.dumps(outputs,indent=2)+"\n",encoding="utf8")
