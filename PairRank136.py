"""Exact independent small-square audit from spin sums, including Gibbs at t=1/5."""
from itertools import combinations
from math import comb
import sympy as sp


def modular_rank(rows,p):
    rows=[[int(v)%p for v in row] for row in rows];r=0
    for j in range(len(rows[0])):
        pivot=next((i for i in range(r,len(rows)) if rows[i][j]),None)
        if pivot is None: continue
        rows[r],rows[pivot]=rows[pivot],rows[r]
        d=pow(rows[r][j],-1,p)
        for i in range(r+1,len(rows)):
            c=rows[i][j]*d%p
            rows[i]=[(a-c*b)%p for a,b in zip(rows[i],rows[r])]
        r+=1
    return r


def walsh(values):
    out=values.copy()
    step=1
    while step<len(out):
        for i in range(0,len(out),2*step):
            for j in range(i,i+step):
                a,b=out[j],out[j+step]
                out[j],out[j+step]=a+b,a-b
        step*=2
    return out


def audit(L):
    n=L*L
    pairs=list(combinations(range(n),2))
    masks=[(1<<i)|(1<<j) for i,j in pairs]
    def distances(i,j):
        return abs(i%L-j%L),abs(i//L-j//L)
    edge={m for (i,j),m in zip(pairs,masks) if sum(distances(i,j))==1}
    e=len(edge)
    levels=[sum(1-2*((s&m).bit_count()%2) for m in edge) for s in range(1<<n)]
    first=walsh(levels)
    gibbs=walsh([6**((e+h)//2)*4**((e-h)//2) for h in levels])
    Z=gibbs[0]
    A=sp.zeros(len(pairs));g=sp.zeros(len(pairs),1);gamma=sp.zeros(len(pairs))
    for i,p in enumerate(masks):
        assert first[p]==(1<<n)*int(p in edge)
        g[i]=int(p in edge)
        for j,q in enumerate(masks):
            # c(0)=0, so the disconnected product has zero linear coefficient.
            a=int(p!=q and (p^q) in edge)
            assert first[p^q]==(1<<n)*a
            A[i,j]=a
            gamma[i,j]=gibbs[p^q]*Z-gibbs[p]*gibbs[q]
    diameter=2*(L-1);seed=sp.Matrix([gibbs[p] for p in masks])
    front=g;v=seed;samples=[];pivot=[]
    for k in range(diameter):
        samples.append(v)
        for i,(a,b) in enumerate(pairs):
            x,y=distances(a,b)
            if x+y>k+1: assert front[i]==0
            if x+y==k+1: assert front[i]==(1<<k)*comb(k+1,x)
        pivot.append(next(i for i,(a,b) in enumerate(pairs) if sum(distances(a,b))==k+1))
        if k+1<diameter:
            front=A*front
            v=gamma*v
    # A nonzero explicit integer minor at the rational physical t=1/5. Removing
    # positive common spin normalizers only rescales its columns.
    witness=sp.Matrix.hstack(*samples).extract(pivot,range(diameter)).det()
    assert witness!=0
    def transforms(v):
        x,y=v%L,v//L
        return [a+L*b for u,w in ((x,y),(y,x)) for a in (u,L-1-u) for b in (w,L-1-w)]
    groups={}
    for ix,(i,j) in enumerate(pairs):
        key=min(tuple(sorted(pair)) for pair in zip(transforms(i),transforms(j)))
        groups.setdefault(key,[]).append(ix)
    orb=list(groups.values());dim=len(orb);p=1000003
    Q=[[int(sum(gamma[a[0],x] for x in b))%p for b in orb] for a in orb]
    initial=[int(seed[a[0]])%p for a in orb]; vectors=[]
    for _ in range(dim):
        vectors.append(initial)
        initial=[sum(a*b for a,b in zip(row,initial))%p for row in Q]
    return diameter,int(sp.sign(witness)),int(witness%p),dim,modular_rank(vectors,p)


if __name__=="__main__":
    for L in (2,3,4):
        print(f"L={L}, diameter, sign, minor mod 1000003, pair orbits, modular Krylov rank:",audit(L),flush=True)
