"""Local response through a four-occurrence interface and, optionally,
a pair of contact occurrences to an auxiliary spin. No external data.
The number of vertices is bounded by seven, irrespective of the radius.
"""
from itertools import product
from collections import Counter
from functools import lru_cache
from Tiles189 import name,tiles

def add(out,A,f=1):
    for k,a in A.items():out[k]+=f*a
def prod(out,A,B,Y,f=1):
    if not A or not B:return
    for (i,a),p in A.items():
        for (j,b),q in B.items():
            if i+j<=Y:out[i+j,a+b]+=f*p*q
def shift(A,r,d,Y):
    return Counter({(i+r,k+d):x for (i,k),x in A.items() if i+r<=Y and x})
def trim(A):
    return Counter({k:v for k,v in A.items() if v})

@lru_cache(maxsize=128)
def transfer(tile,M,Y):
    """Read one tagged monomial of the full one-spin propagator.
    Strip s^m. Each entry is indexed by (power of y=s^2, power of theta).
    """
    li,lo,pair,cross,E=tile
    aux=1<<(li+lo)
    count=Counter(E)
    if cross>=0:
        count.update([(li,li+lo),(li+cross,li+lo)])
    es=list(count)
    tags=list(product(*(range(count[t]+1) for t in es)))
    ix={t:i for i,t in enumerate(tags)}
    N=len(tags)
    cuts=[[(ix[r],ix[tuple(i-j for i,j in zip(t,r))])
             for r in product(*(range(m+1) for m in t))] for t in tags]
    # Parity determines a unique Walsh mask for each tag. The layer
    # polynomial D contributes 1 on each square-free subtag.
    masks=[]
    for t in tags:
        v=0
        for (p,q),w in zip(es,t):
            if w%2:v^=(1<<p)^(1<<q)
        masks.append(v)
    step=[[j for i,j in row if max(tags[i])<=1] for row in cuts]
    scalar=[i for i,b in enumerate(masks) if not b]
    mark=1^(1<<pair)
    assert masks[-1]==mark
    target=[i for i,b in enumerate(masks) if b==mark]
    def empty():
        return [Counter() for _ in range(N)]
    alpha,f,eta,G=empty(),empty(),empty(),empty()
    alpha[0]=f[0]=eta[0]=Counter({(0,0):1})
    for i,b in enumerate(masks):
        if not i:continue
        v=Counter()
        for j in step[i]:
            if j<i:add(v,eta[j])
        if not b:
            alpha[i]=trim(v)
            continue
        for r,j in cuts[i]:
            if r:prod(v,alpha[r],f[j],Y,-1)
        h=b.bit_count()//2
        z=int(bool(b&aux))
        # (1-y^h theta^z)^{-1}
        for a in range(Y//h+1):add(f[i],shift(v,a*h,a*z,Y))
        f[i]=trim(f[i])
        eta[i]=shift(f[i],h,z,Y)
    for i in scalar:
        for a,b in cuts[i]:prod(G[i],f[a],eta[b],Y)
        G[i]=trim(G[i])
    def normalized(P,B,indices):
        assert B[0]=={(0,0):1}
        for i in indices:
            for a,b in cuts[i]:
                if a:prod(P[i],B[a],P[b],Y,-1)
            P[i]=trim(P[i])
        return P
    def read(X):
        P=empty()
        for i in target:
            for a,b in cuts[i]:prod(P[i],f[a],X[b],Y)
        return dict(normalized(P,G,target)[-1])
    rows=[read(eta)]
    X=f
    for m in range(1,M+1):
        V=empty()
        for i,b in enumerate(masks):
            g=b^(1<<pair)
            V[i]=shift(X[i],(g.bit_count()-1)//2,int(bool(g&aux)),Y)
        rows.append(read(V))
        if m<M:
            W=empty()
            for i in range(N):
                for j in step[i]:add(W[i],V[j])
            X=normalized(W,alpha,range(N))
    return rows

if __name__=='__main__':
    for term in (True,False):
        for t in tiles(term):
            if any(sum(v==j for u,v in set(t[4]))>2 for j in range(t[0],t[0]+t[1])):continue
            g=transfer(t,2,1)
            print(name(t),g[1])
