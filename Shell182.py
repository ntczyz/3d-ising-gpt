"""Normalized layer defect. The maximal number of edges selected in any one
layer is 2*(extra+1), regardless of radius. No old numerical tables enter.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from Corner180 import graph
import json
root=Path(__file__).resolve().parent
def vec(r):return [defaultdict(int) for _ in range(r+1)]
def add(y,x,k):
    if k:
        for m,v in x.items():y[m]+=k*v
def divide(y,den,r):
    assert den[0]==1
    for i in range(1,r+1):
        for d in range(1,i+1):
            add(y[i],y[i-d],-den[d])
def calc(M,r):
    """Return [q^0..q^r] (D_M / D_(M-1) - 1) / q^M, with q=t^2."""
    if M<2 or r<0:
        raise ValueError("require M >= 2 and r >= 0")
    G=graph(M)
    layers=[sorted(v for v in G if sum(map(abs,v))==j) for j in range(M+1)]
    b=vec(r); b[0][0]=1
    x=vec(r)
    for j in range(1,M+1):
        a,c=layers[j-1],layers[j]
        # Each edge has one bit at each end in the left and right layers.
        ix={v:1<<k for k,v in enumerate(a)}
        E=[(ix[u],1<<l) for l,v in enumerate(c) for u in G[v] if u in ix]
        if j==1:x[0][0]=1
        V=vec(r);V[0][0]=1
        U=vec(r)
        def accept(p,q,d,multiplicity=1):
            if j==M and q:return
            for k in range(r+2-d):
                dest=d-1+k
                if q.bit_count()>2*(r+1-dest):continue
                z=x[k].get(p,0)
                if z:U[dest][q]+=multiplicity*z
                if j>1 and dest<r:
                    w=b[k].get(p,0)
                    if w:V[dest+1][q]+=multiplicity*w
        if j<M:
            for d in range(1,r+2):
                for chosen in combinations(E,2*d):
                    p=q=0
                    for u,v in chosen:p^=u;q^=v
                    accept(p,q,d)
        else:
            # Last outgoing boundary has zero parity at every vertex.
            tmp={(0,0):1}
            for l in range(len(c)):
                ins=[u for u,v in E if v==1<<l]
                nxt=defaultdict(int)
                for (p,d),w in tmp.items():
                    nxt[p,d]+=w
                    for h in range(1,min(len(ins)//2,r+1-d)+1):
                        for sub in combinations(ins,2*h):
                            nxt[p^sum(sub),d+h]+=w
                tmp=nxt
            for (p,d),w in tmp.items():
                # Same update as all other layers. The outgoing parity is
                # empty, but the denominator b*T can still contain loops.
                if d:
                    accept(p,0,d,w)
        v=[f[0] for f in V];u=[f[0] for f in U]
        if j==M:
            divide(U,v,r)
            return [f[0] for f in U]
        divide(V,v,r)
        for i in range(r+1):
            for k in range(i+1):add(U[i],V[i-k],-u[k])
        den=[v[i]+(u[i-j] if i>=j else 0) for i in range(r+1)]
        divide(U,den,r)
        b,x=V,U
        assert all(xi[0]==0 for xi in x)
if __name__=='__main__':
    records={}
    for m in range(2,6):
        vals=calc(m,2)
        records[m]=vals
        print(m,vals,flush=True)
    (root/'Shell182.json').write_text(json.dumps(records,indent=2)+'\n')
