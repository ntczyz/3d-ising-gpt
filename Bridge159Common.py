"""Common commutants of free and fixed corners at width three. Exact modular rank."""
from pathlib import Path
from itertools import product
import json
import numpy as np

P = 65537
W = 3
Q = 1<<W
I64 = np.int64


def rev(x):
    return 4*(x&1)+(x&2)+(x>>2)


def matrix(n,a,b,c=None):
    """Integers mod P. t=a/b, with uniform denominators cleared."""
    D = np.array([(b+a if ((x>>1)^x)&1==0 else b-a) *
                  (b+a if ((x>>2)^(x>>1))&1==0 else b-a) for x in range(Q)],dtype=I64)
    v = np.array([(b+a)**(W-k)*(b-a)**k for k in range(W+1)],dtype=I64)
    V = np.array([[v[(x^y).bit_count()] for y in range(Q)] for x in range(Q)])
    H = np.ones((1,1),dtype=I64)
    wires = np.ones((Q,1),dtype=I64)
    B = np.ones((1,1),dtype=I64)
    for _ in range(n):
        m = len(H)
        core = np.zeros((m*Q,m*Q),dtype=I64)
        for x in range(Q):
            core[x*m:x*m+m,x*m:x*m+m] = H * wires[x,:,None] * wires[x,None,:] % P * D[x] % P
        B = np.kron(V,B)%P
        H = B @ core % P @ B % P
        wires = (V[:,:,None]*D[None,:,None]*wires[None,:,:]%P).reshape(Q,-1)
    return H if c is None else H*wires[c,:,None]%P


def rank(a):
    m,n = a.shape
    a = a.copy()
    r=0
    for j in range(n):
        nz = np.flatnonzero(a[r:,j])
        if not len(nz):
            continue
        i = r+nz[0]
        if i != r:
            a[[i,r]] = a[[r,i]]
        a[r,j:] = a[r,j:] * pow(int(a[r,j]),-1,P) % P
        rows = np.flatnonzero(a[r+1:,j])+r+1
        if len(rows):
            a[rows,j:] = (a[rows,j:] - a[rows,j,None]*a[r,j:]) % P
        r += 1
    return r


def krylov(a,x):
    y = np.zeros_like(a)
    y[:,0] = x
    for j in range(1,len(a)):
        y[:,j] = a @ y[:,j-1] % P
    return y


def natural(n,c,A,B):
    # Explicit automorphism matrices: simultaneously reverse or negate every row.
    acts = [(r,s) for r,s in product([False,True],repeat=2)
            if c is None or ((rev(c) if r else c) ^ (Q-1 if s else 0))==c]
    test = []
    for r,s in acts:
        ids = [sum(((rev(x) if r else x) ^ (Q-1 if s else 0)) << (W*j)
                   for j,x in enumerate(v[::-1])) for v in product(range(Q),repeat=n)]
        assert np.array_equal(A[ids,:][:,ids],A)
        assert np.array_equal(B[ids,:][:,ids],B)
        test.append(ids)
    # One orbit with mutually distinct images proves independence of permutations.
    assert any(len(set(x))==len(acts) for x in zip(*test))
    return len(acts)


def examine(n,c):
    A,B = [matrix(n,a,b,c) for a,b in [(1,4),(2,5)]]
    known = natural(n,c,A,B)
    N = len(A)
    x = np.arange(1,N+1,dtype=I64)
    x = (x**3+321*x+77)%P
    T = (A + 19*B)%P
    K = krylov(T,x)
    r = rank(K)
    out = dict(n=n,c=c,size=N,known=known,cyclic=r)
    if r==N:
        D = (krylov(T,A@x%P)-A@K)%P
        d = N-rank(D)
        out['upper'] = d
        assert d>=known
        if d>known:
            y = (x*x+31)%P
            E = (krylov(T,A@y%P)-A@krylov(T,y))%P
            out['upper2'] = N-rank(np.vstack([D,E]))
    print(out,flush=True)
    return out


if __name__=='__main__':
    rows = [examine(n,c) for n in range(1,4) for c in [None,0,1,2]]
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
