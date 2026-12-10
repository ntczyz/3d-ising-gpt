"""Different check: ordinary one-variable parity matrices then full-key Möbius inversion."""
from collections import Counter
from itertools import combinations, permutations
from gmpy2 import mpq
from BulkPortSix146 import rooted_classes


def canon(edges):
    # Unmarked components cancel in every normalized central correlation.
    vertices={0}
    while True:
        n=vertices|{j for e in edges if vertices.intersection(e) for j in e}
        if n==vertices: break
        vertices=n
    edges=[e for e in edges if set(e)<=vertices]
    def encode(p):
        lab={v:k for k,v in enumerate((0,)+p)}
        return tuple(sorted(tuple(sorted((lab[i],lab[j]))) for i,j in edges))
    return min(encode(p) for p in permutations(vertices-{0}))


def dense(graph,v,n):
    N=1<<(1+max((max(e) for e in graph),default=0))
    w=[v**s.bit_count() for s in range(N)]
    shifts=[(1<<i)|(1<<j) for i,j in graph]
    def vec():
        return [[mpq(0)]*N for _ in range(n+1)]
    def T(x):
        u=[[z*w[j] for j,z in enumerate(row)] for row in x]
        for m in shifts:
            for k in range(n,0,-1):
                u[k]=[z+u[k-1][j^m] for j,z in enumerate(u[k])]
        return u
    def Z(x):
        return [[r[j^1] for j in range(N)] for r in x]
    r=vec(); r[0][0]=1
    lam=[mpq(1)]+[mpq(0)]*n
    for k in range(1,n+1):
        rhs=T(r)[k]
        lam[k]=rhs[0]
        for s in range(1,N):
            r[k][s]=(rhs[s]-sum(lam[l]*r[k-l][s] for l in range(1,k)))/(1-w[s])
    left=[[w[s]*a for s,a in enumerate(row)] for row in r]
    def dot(x):
        return [sum(a*b for j in range(k+1) for a,b in zip(left[k-j],x[j])) for k in range(n+1)]
    def mul(x,y):
        return [sum(x[j]*y[k-j] for j in range(k+1)) for k in range(n+1)]
    def div(x,y):
        out=[]
        for k in range(n+1):
            out.append((x[k]-sum(out[j]*y[k-j] for j in range(k)))/y[0])
        return out
    norm=dot(r)
    h=Z(r)
    pars=[]
    den=norm
    for _ in range(3):
        h=T(h)
        den=mul(den,lam)
        pars.append(div(dot(Z(h)),den))
    four=div(dot(Z(T(Z(T(Z(T(Z(r)))))))),den)
    x,y,z=pars
    return four[n]-mul(x,x)[n]+mul(y,y)[n]-mul(x,z)[n]


def check(n,v):
    supports={}
    for g,multiplicity in rooted_classes(n).items():
        # Deduplicate physical supports independently of multiplicities.
        key=canon(tuple((i,j) for i,j,m in g))
        supports[key]=None
    # Count rooted embeddings of unweighted supports directly into the square lattice.
    def embed(es):
        vertices=list(range(1+max(max(e) for e in es)))
        images=[None]*len(vertices); images[0]=(0,0)
        occupied={(0,0)}
        def rec(i):
            if i==len(vertices): return 1
            adjacent=[j for j in range(i) if (j,i) in es]
            # Canonical lexical labelling picks a connected prefix.
            assert adjacent
            x,y=images[adjacent[0]]
            ct=0
            for a,b in ((1,0),(-1,0),(0,1),(0,-1)):
                p=x+a,y+b
                if p in occupied or any(abs(p[0]-images[j][0])+abs(p[1]-images[j][1])!=1 for j in adjacent):continue
                occupied.add(p);images[i]=p
                ct+=rec(i+1);occupied.remove(p)
            return ct
        aut=sum(tuple(sorted(tuple(sorted((perm[i],perm[j]))) for i,j in es))==es
                for tail in permutations(vertices[1:]) for perm in [(0,)+tail])
        return rec(1)//aut
    coeff=Counter()
    for es in supports:
        multiplicity=embed(es)
        for k in range(len(es)+1):
            for sub in combinations(es,k):
                coeff[canon(sub)]+=multiplicity*(-1)**(len(es)-k)
    value=sum(c*dense(es,v,n) for es,c in coeff.items() if c)
    exp=24*v**4*(1-v**2) if n==4 else 96*v**4*(3*v**6+v**4+6*v**2+9)/(1-v**4)
    assert value==exp
    return str(value)


if __name__=='__main__':
    for v in (mpq(1,3),mpq(1,2),mpq(109,500)):
        print(v,check(4,v),check(6,v),flush=True)
