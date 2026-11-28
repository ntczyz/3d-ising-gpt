"""Direct conditioned sums and Walsh matching for a six-layer linear pack."""
from fractions import Fraction
from itertools import product
from math import log
import numpy as np
from PartitionDesign12 import A,B,D,plus,minus

OFF=((-2,1,1),(0,0,0),(2,-1,-1))

def hidden(n,w,o):
    k,r=divmod(n,len(w))
    p=tuple(o[i]+k*w.count(i)+w[:r].count(i) for i in range(3))
    return {p} if n%2 else {p,plus(minus(p,D[w[r-1]]),D[w[r]])}

def normal(p,w):
    k=sum(p)//len(w)
    return tuple(p[i]-k*w.count(i) for i in range(3))

def build(w):
    graphs=[]; halos=[]
    for o in OFF:
        H=set.union(*(hidden(n,w,o) for n in range(len(w))))
        graph={tuple(sorted((p,normal(q,w)))) for p in H for d in D
               for q in [plus(p,d),minus(p,d)]}
        graph={e for e in graph if e[0]!=e[1]}
        halo={p for e in graph for p in e}-H
        graphs.append((H,graph));halos.append(halo)
    wL,mid,wR=halos
    assert not (wL&wR)
    assert not any(normal(plus(p,d),w) in wR or normal(minus(p,d),w) in wR
                   for p in wL for d in D)
    J=sorted(wL&mid);K=sorted(wR&mid)
    return [(H,{e for e in G if set(e)<=H|set(J+K)}) for H,G in graphs],J,K

def coefficients(H,edges,ports):
    idx={p:i for i,p in enumerate(sorted(H)+ports)}
    a=np.zeros(1<<len(idx),dtype=object);a[0]=1;ids=np.arange(len(a))
    for p,q in sorted(edges):
        a=41*a+9*a[ids^(1<<idx[p])^(1<<idx[q])]
    return a[::1<<len(H)]

def encoded(H,edges,ports):
    # Tree solution for each source mask; each chord supplies one binary
    # cycle direction. Integer base 2^100 exceeds the 2^90 bound below.
    edges=sorted(edges)
    verts=sorted(H)+ports
    start=verts[0];paths={start:0};tree=set();queue=[start]
    for v in queue:
        for j,(a,b) in enumerate(edges):
            if v!=a and v!=b:continue
            u=b if v==a else a
            if u not in paths:
                paths[u]=paths[v]^(1<<j);tree.add(j);queue.append(u)
    assert len(paths)==len(verts)
    cycles=[0]
    for j,(a,b) in enumerate(edges):
        if j not in tree:
            c=paths[a]^paths[b]^(1<<j)
            cycles += [d^c for d in cycles]
    out=[]
    for s in range(1<<len(ports)):
        if s.bit_count()%2:
            out.append(0);continue
        p=0
        for i,u in enumerate(ports):
            if s>>i&1:p^=paths[u]
        out.append(sum(1<<(100*(p^c).bit_count()) for c in cycles))
    return np.array(out,dtype=object)

def gap_poly(gs,J,K):
    l=encoded(*gs[0],J);r=encoded(*gs[2],K)
    m=encoded(*gs[1],J+K).reshape((len(r),len(l))).T
    z=(l@m@r)*m[0,0] - (l@m[:,0])*(m[0,:]@r)
    coeff=[];base=1<<100
    while z:
        k=z%base
        if k>base//2:k-=base
        coeff.append(k);z=(z-k)//base
    return coeff

def main():
    for word in (A,B,A+B,B+A):
        build(word)
    gs,J,K=build(A[:6])
    L=coefficients(*gs[0],J);R=coefficients(*gs[2],K)
    M=coefficients(*gs[1],J+K).reshape((len(R),len(L))).T
    exact=L@M@R
    # Full independent copies (all parity masks retained), then source match.
    assert exact==(np.multiply.outer(L,R)*M).sum()
    assert all(a==0 for i,a in enumerate(L) if i.bit_count()%2)
    assert all(b==0 for j,b in enumerate(R) if j.bit_count()%2)
    # Direct spin-side convolution cross-check using unnormalized transforms.
    def had(n):
        return np.array([[(-1)**((s&i).bit_count()) for i in range(n)] for s in range(n)],dtype=object)
    h,k=had(len(L)),had(len(R))
    assert (h@L)@(h@M@k)@(k@R) == (len(L)*len(R))*exact
    ratio=Fraction(exact*M[0,0],(L@M[:,0])*(M[0,:]@R))
    print("wing interfaces",len(J),len(K),"edges",[len(g) for _,g in gs])
    print("exact/(LM*MR/M0)-1",float(ratio-1),"log",log(ratio))
    assert ratio>1
    co=gap_poly(gs,J,K)
    print("gap first and last coefficients",next((i,c) for i,c in enumerate(co) if c),len(co)-1,co[-1])
    import sympy as sp
    t=sp.symbols('t')
    gap=sp.Poly.from_list(co[::-1],t)
    residual=gap
    for h in (t,1-t,1+t):
        f=sp.Poly(h,t);m=0
        while residual.rem(f).is_zero: residual=residual.exquo(f);m+=1
        print("factor",h,"power",m)
    print("residual degree and coefficient signs",residual.degree(),min(residual.all_coeffs()),max(residual.all_coeffs()))
    import TripleRibbon13b as tri
    # The 4-site separator in layers 1,2,3 is common to both modules.
    old=tri.OFF[:]
    try:
        tri.OFF[:]=OFF
        for w,det in [(A,936),(B,20)]:
            edges=[]
            for n in [1,2]:
                _,_,cross=tri.slice_edges(n,w)
                edges.extend(((n,i),(n+1,j)) for i,j in cross)
            cut={(1,0),(3,2),(3,3),(3,4)}
            seen={(1,i) for i in range(5)}-cut
            while True:
                new=(seen|{a for a,b in edges if b in seen}|{b for a,b in edges if a in seen})-cut
                if new==seen:break
                seen=new
            assert not seen & {(3,i) for i in range(5)}
            mat=tri.product(w,1,13)
            power=mat.copy();seq=[]
            for i in range(15):
                seq.append(int(power.trace()%tri.prime));power=power@mat%tri.prime
            got=int(sp.Matrix([seq[i:i+8] for i in range(8)]).det())%tri.prime
            assert got==det
            print("period trace Hankel(8), determinant mod 1009:",got)
    finally:
        tri.OFF[:]=old
    return ratio
if __name__=='__main__':
    main()
