"""All-multiplicity comb-tree logarithmic coefficients with outward integer certification."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
import json
import gmpy2 as g
import numpy as np
from FullFork144 import P,Q


PREC = 1 << 330
GOAL_DEN = 10**47
SCALE = 10**40


def operators(p):
    L = len(p)-1
    m = L+sum(p)
    n = m+1
    high = 2*(n//2)
    shape = (2,)*L+tuple(k+1 for k in p)
    occ = []
    for labels in product(*(range(j) for j in shape)):
        chain = (0,)+labels[:L]+(0,)
        leaves = labels[L:]
        active = sum(leaves)+sum((k+chain[i]+chain[i+1])%2 for i,k in enumerate(leaves))
        occ.append(P**active*Q**(high-active))
    diagonal = np.array(occ,dtype=object).reshape(shape)
    amp = Q**(m+high)

    def apply(z):
        for axis,dim in enumerate(shape):
            if dim==1:
                continue
            a = np.moveaxis(z,axis,0)
            x,y = a[0],a[1]
            if dim==2:
                out = np.stack([Q*x+P*y,P*x+Q*y])
            else:
                zz = a[2]
                out = np.stack([Q*Q*x+2*P*Q*y+P*P*zz,
                                P*Q*x+(Q*Q+P*P)*y+P*Q*zz,
                                P*P*x+2*P*Q*y+Q*Q*zz])
            z = np.moveaxis(out,0,axis)
        return z*diagonal

    return shape,amp,apply


def root_interval(p):
    shape,amp,apply = operators(p)
    z = np.full(shape,PREC,dtype=object)
    for k in range(120):
        w = apply(z)
        if k>=25 and k%5==0:
            low=hi=0
            a,b = w.ravel(),z.ravel()
            for i in range(1,a.size):
                if a[i]*b[low]<a[low]*b[i]: low=i
                if a[i]*b[hi]>a[hi]*b[i]: hi=i
            lo = g.mpq(a[low],amp*b[low])
            up = g.mpq(a[hi],amp*b[hi])
            if (up-lo)*GOAL_DEN<1:
                return lo,up,k+1
        z = np.maximum(1,(w*PREC)//w.flat[0])
    raise RuntimeError(("Collatz width",p))


def check_original_matrix(p):
    """Compare the full action on every basis vector against the true unlumped flips."""
    shape,amp,apply = operators(p)
    L = len(p)-1
    edges = [(i,i+1) for i in range(L)]
    leaves = []
    for i,k in enumerate(p):
        ids = []
        for _ in range(k):
            ids.append(len(edges))
            edges.append((i,len(edges)+1))
        leaves.append(ids)
    m = len(edges)
    high = 2*((m+1)//2)
    lump,diag = [],[]
    assert amp == Q**(m+high)
    for mask in range(1<<m):
        end = 0
        for j,(a,b) in enumerate(edges):
            if mask & (1<<j):
                end ^= (1<<a)|(1<<b)
        diag.append(P**end.bit_count()*Q**(high-end.bit_count()))
        ids = [(mask>>i)&1 for i in range(L)]
        ids += [sum((mask>>j)&1 for j in group) for group in leaves]
        lump.append(np.ravel_multi_index(tuple(ids),shape))
    size = prod(shape)
    for col in range(size):
        beta = np.zeros(size,dtype=object)
        beta[col] = 1
        expected = apply(beta.reshape(shape)).ravel()
        x = [int(i==col) for i in lump]
        for j in range(m):
            bit = 1<<j
            x = [Q*value+P*x[i^bit] for i,value in enumerate(x)]
        assert all(x[i]*diag[i]==expected[k] for i,k in enumerate(lump))
    return size*(1<<m)


def floor(q):
    return q.numerator//q.denominator


def ceil(q):
    return -floor(-q)


def log_bounds(q):
    """Symmetric atanh remainder, valid for all positive q including q<1."""
    x = (q-1)/(q+1)
    middle = 2*(x+x**3/3+x**5/5)
    error = 2*abs(x)**7/(7*(1-x*x))
    return middle-error,middle+error


def run(L):
    classes = Counter()
    for p in product(range(3),repeat=L+1):
        classes[min(p,p[::-1])] += (-2)**p.count(1)
    lower,upper = g.mpq(1),g.mpq(1)
    roots = []
    for p,c in classes.items():
        lo,hi,steps = root_interval(p)
        lower *= (lo if c>0 else hi)**c
        upper *= (hi if c>0 else lo)**c
        roots.append(dict(leaves=p,coefficient=c,iterations=steps,lambda_lo=str(lo),lambda_hi=str(hi)))
    assert lower<=upper
    # Reduce rational bit length with directed rounding before applying monotonic log.
    simple = 10**62
    low = log_bounds(g.mpq(floor(lower*simple),simple))[0]
    high = log_bounds(g.mpq(ceil(upper*simple),simple))[1]
    a,b = int(floor(low*SCALE)),int(ceil(high*SCALE))
    print(L,len(roots),a,b,"units of 1e-40",flush=True)
    return dict(length=L,number_of_classes=len(roots),lower_integer=a,upper_integer=b,roots=roots)


if __name__=="__main__":
    entry_checks = sum(check_original_matrix(p) for p in ((2,2),(2,1,2),(2,2,1)))
    rows=[]
    for L in (1,2,3,4):
        rows.append(run(L))
        out=dict(activity=f"{P}/{Q}",scale=SCALE,entry_checks=entry_checks,rows=rows)
        Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=1)+"\n",encoding="utf-8")
