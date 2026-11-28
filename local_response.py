"""Connected one-layer response on tilted periodic sections, with wrap multiplicities."""
from collections import Counter
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from math import cosh, log

import numpy as np
from tilted_elimination import Doubled


def geometry(nx, ny, forward=False):
    step = 1 if forward else -1
    stars = []
    edges = Counter()
    for x in range(nx):
        for y in range(ny):
            i = x * ny + y
            j = ((x + step) % nx) * ny + y
            k = x * ny + (y + step) % ny
            stars.append((i, j, k))
            for a, b in ((i, j), (j, k), (k, i)):
                edges[tuple(sorted((a, b)))] += 1
    assert all(i != j for i, j in edges)
    return stars, edges


def observables(nx, ny, forward=False):
    n = nx * ny
    bits = np.arange(1 << n)[:, None] >> np.arange(n) & 1
    spins = 2 * bits - 1
    stars, edges = geometry(nx, ny, forward)
    fields = sum(spins[:, [s[j] for s in stars]] for j in range(3))
    energy = sum(a * spins[:, i] * spins[:, j] for (i, j), a in edges.items())
    return fields, energy, edges


def responses(m, edges):
    b = np.zeros(len(m), dtype=m.dtype)
    v = np.zeros_like(b)
    neighbor = np.zeros_like(m)
    for (i, j), a in edges.items():
        b += a * m[:, i] * m[:, j]
        neighbor[:, i] += a * m[:, j]
        neighbor[:, j] += a * m[:, i]
        v += a*a * (1-m[:, i]**2) * (1-m[:, j]**2)
    v += np.sum((1-m**2)*neighbor**2, axis=1)
    return b, v


def witness(nx, ny):
    fields, energy, edges = observables(nx, ny, forward=True)
    # Three integer coefficients identify B for arbitrary K.
    weak = np.sign(fields) * (abs(fields) == 1)
    strong = np.sign(fields) * (abs(fields) == 3)
    def pairs(x, y):
        return sum(a*x[:, i]*y[:, j] for (i, j), a in edges.items())
    keys = zip(energy, pairs(weak,weak), pairs(weak,strong)+pairs(strong,weak), pairs(strong,strong))
    q = Fraction(14,9)
    means = np.array([np.sign(h)*((q**abs(int(h))-1)/(q**abs(int(h))+1))
                      for h in (-3,-1,1,3)], dtype=object)
    b,v = responses(means[(fields+3)//2],edges)
    seen = {}
    for s,key in enumerate(keys):
        if key in seen and v[s] != v[seen[key]]:
            t=seen[key]
            print("collision",nx,ny,t,s,tuple(key),"variance difference",v[t]-v[s])
            return
        seen[key]=s
    print("no variance collision",nx,ny)


def compare(nx, ny, a=14, b=9):
    op = Doubled(nx//2,ny,a,b)
    fields,energy,edges = observables(nx,ny)
    k=log(a/b)/2
    j=log(cosh(3*k)/cosh(k))/4
    response,var=responses(np.tanh(k*fields),edges)
    for name,correction in [('E',0),('E+B',j*response),('E+B+V',j*response+j*j*var/2)]:
        trial_log=j*energy+correction
        # Quantize only the choice of positive trial vector; transfer acts exactly.
        trial=np.rint(10**10*np.exp(trial_log-max(trial_log))).astype(np.int64).astype(object)
        x=trial.reshape(op.d,op.d).T.copy()
        assert x.min()>0
        y=op.apply(x)
        ratios=[Fraction(int(u),int(v)) for u,v in zip(y.flat,x.flat)]
        with localcontext() as ctx:
            ctx.prec=60
            bounds=[]
            for r,rounding in zip((min(ratios),max(ratios)),(ROUND_FLOOR,ROUND_CEILING)):
                log_ratio=Decimal(r.numerator).ln()-Decimal(r.denominator).ln()
                p=log_ratio/(nx*ny)-Decimal('1.5')*Decimal(a*b).ln()
                bounds.append(p.quantize(Decimal('0.000001'),rounding=rounding))
        print(nx,ny,name,*bounds)


if __name__ == '__main__':
    for shape in ((3,3),(4,3)):
        witness(*shape)
    for shape in ((4,2),(4,3)):
        compare(*shape)
