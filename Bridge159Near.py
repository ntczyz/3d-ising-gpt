"""Endpoint permutation. Exact local series and a separate all-entry numerical check."""
from itertools import product
from pathlib import Path
import json
import math
import random
import numpy as np


def graph(n,x,y):
    """Free three-row corner with the endpoint contact omitted."""
    nodes = list(product(range(n),range(n),range(3)))
    neighbors = {v:[] for v in nodes}
    fields = {v:[] for v in nodes}
    for v in nodes:
        i,j,k = v
        if i==0 and (j,k)!=(n-1,0):
            fields[v].append(x[j][k])
        if j==0:
            fields[v].append(y[i][k])
        for d in range(3):
            for a in [1,-1]:
                u=list(v)
                u[d]+=a
                if tuple(u) in neighbors:
                    neighbors[v].append(tuple(u))
    return neighbors,fields


def coeff(graph,root,order):
    """Formal cavity ratio. Each new source is a signed fixed neighbor."""
    neighbors,fields=graph
    def recur(v,d,removed,forced):
        if d==0:
            return [0]
        incoming = [[0,s] for s in fields[v]+forced.get(v,[])]
        others = [u for u in neighbors[v] if u not in removed]
        for i,u in enumerate(others):
            # Consecutive ratios: earlier neighbors set to +, later to -.
            shifted = dict(forced)
            for j,w in enumerate(others):
                if i!=j:
                    shifted[w]=shifted.get(w,[])+[1 if j<i else -1]
            incoming.append([0]+recur(u,d-1,removed|{v},shifted))
        def mul(plus):
            a=[1]+[0]*d
            for b in incoming:
                for j in range(d,0,-1):
                    a[j] += sum(plus*a[j-k]*b[k] for k in range(1,min(j+1,len(b))))
            return a
        p,m=mul(1),mul(-1)
        out=[0]
        for i in range(1,d+1):
            y = p[i]-m[i]-sum((p[i-j]+m[i-j])*out[j] for j in range(i))
            assert y%2==0
            out.append(y//2)
        return out
    return recur(root,order,set(),{})


def jets():
    rng=random.Random(421)
    rows=[]
    for n in [3,4,5,7]:
        samples=[]
        for rep in range(32):
            x,y = [[[rng.choice([-1,1]) for k in range(3)] for j in range(n)] for _ in range(2)]
            x[-1][1]=-x[-2][0]
            if rep%2==1:
                x[-3][0]=x[-1][2]=-x[-2][1]
            a=coeff(graph(n,x,y),(0,n-1,0),4)
            expected=x[-3][0]+2*x[-2][1]+x[-1][2]+(y[0][0] if n==3 else 0)
            assert a[:4]==[0,0,0,expected],(n,x,y,a,expected)
            samples.append(a)
        rows.append(dict(n=n,trials=len(samples),nonzero3=sum(t[3]!=0 for t in samples),
                         nonzero4_if3zero=sum(t[3]==0 and t[4]!=0 for t in samples)))
    return rows


def verify(n,t):
    words=list(product(range(8),repeat=n))
    N=len(words)
    def mismatch(a,b):
        return (a^b).bit_count()
    d=np.array([2-2*((i^(i>>1))&3).bit_count() for i in range(8)])
    D=np.array([(1+t)**((2+e)//2)*(1-t)**((2-e)//2) for e in d])
    V=np.array([[(1+t)**(3-mismatch(i,j))*(1-t)**mismatch(i,j)/8 for j in range(8)]
                for i in range(8)])
    G=np.ones((1,1))
    K=np.ones((1,1))
    W=np.ones((8,1))
    for _ in range(n):
        m=len(G)
        core=np.zeros((8*m,8*m))
        for i in range(8):
            core[i*m:i*m+m,i*m:i*m+m]=D[i]*G*W[i,:,None]*W[i,None,:]
        K=np.kron(V,K)
        G=K @ core @ K
        W=(V[:,:,None]*D[None,:,None]*W[None,:,:]).reshape(8,-1)
    perm=[i^1 if ((z[-1]>>1)^z[-2])&1 else i for i,z in enumerate(words)]
    assert [perm[j] for j in perm]==list(range(N))
    for c in range(8):
        def energy(z):
            return sum(d[x]+3-2*mismatch(y,x) for x,y in zip(z,(c,)+z))
        assert all(energy(words[i])==energy(words[perm[i]]) for i in range(N))
    K0=math.atanh(t)
    eps=t*min(math.tanh(3*K0),10*t*math.atanh(t*math.tanh(6*K0)))
    bound=4*eps/(1-eps**2)
    def defect(M):
        return float(np.max(abs(M[perm,:]-M[:,perm])/M))
    obs=defect(G)
    fixed=[defect(W[c,:,None]*G) for c in range(8)]
    assert 0<obs<bound and max(abs(v-obs) for v in fixed)<1e-9
    return dict(n=n,t=t,states=N,moved=sum(i!=j for i,j in enumerate(perm)),
                free=obs,fixed_range=[min(fixed),max(fixed)],bound=bound)


if __name__=='__main__':
    out=dict(series=jets(),measurements=[verify(3,t) for t in [.025,.05,.1,.2,.4,.7]])
    print(out)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
