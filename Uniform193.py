"""Sixth uniform response at K0 of the cubic Ising torus.
An exhaustive sparse-source search for L=4,8 makes no star assumption.
All extensions of each source by six incident bonds are actually formed.
The opposite side is first tested by the binary graph, not by its shape.
In addition at L>=16 only the first side uses the support theorem.
"""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction
from Grid193 import save
from Spokes193 import lattice,xormul
from Dyadic193 import sites,solve

def neigh(L,v):
    return [v[:i]+((v[i]+s)%L,)+v[i+1:] for i in range(3) for s in (-1,1)]

def sphere(L,c,a):
    return tuple(sorted(c[:i]+((c[i]+a*s)%L,)+c[i+1:] for i in range(3) for s in (-1,1)))

def sparse(L):
    color,ix,B=sites(3,L)
    tab={}
    for w in B[1]:
        while w:
            j=w.bit_length()-1
            if j not in tab:tab[j]=w;break
            w^=tab[j]
    def red(w):
        for j,v in sorted(tab.items(),reverse=True):
            if (w>>j)&1:w^=v
        return w
    n=len(color[0]);sy=[red(1<<i) for i in range(n)]
    assert len(set(sy))==n and 0 not in sy
    pairs={sy[0]^sy[i]^sy[j]:(i,j) for i,j in combinations(range(1,n),2)}
    assert not set(pairs).intersection(sy)
    assert len(pairs)==(n-1)*(n-2)//2
    triples=0;found=[]
    for i,j,k in combinations(range(1,n),3):
        triples+=1
        rec=pairs.get(sy[i]^sy[j]^sy[k])
        if rec is not None and rec[1]<i:
            found.append(tuple(color[0][v] for v in (0,*rec,i,j,k)))
    a=[1<<j for j in range(L.bit_length()-2)]
    expected=[sphere(L,c,t) for t in a for c in sphere(L,(0,0,0),t)]
    assert len(set(found))==len(found)==len(expected) and sorted(found)==sorted(expected)
    # a full weight enumerator in the base case; no classification is used
    hist=None
    if L==4:
        basis=list(tab.values()); x=0; hist=[0]*(n+1)
        for i in range(1<<len(basis)):
            if i:x^=basis[(i&-i).bit_length()-1]
            hist[x.bit_count()]+=1
        assert not any(hist[1:6]) and hist[6]==32
    return dict(L=L,rows=n,rank=len(tab),triple_tests=triples,weight6_through_origin=len(found),
                weight6_one_side=len(found)*n//6,base_histogram=hist)

def closed(L):
    o=(0,0,0)
    def dfs(v,path):
        if len(path) in (4,6) and o in neigh(L,v):
            totals[len(path)]+=1
        if len(path)<6:
            for u in neigh(L,v):
                if u not in path:dfs(u,path+[u])
    totals=Counter();dfs(o,[o])
    return {d:Fraction(totals[d],2*d) for d in (4,6)}

def extensions(L):
    power,Q,_=lattice(L)
    def encode(v):return 1<<(v[0]+L*(v[1]+L*v[2]))
    p=L//2
    radii=[1<<j for j in range(L.bit_length()-2)]
    cyc=closed(L)
    n=L**3;out=[];c6=cyc[6]
    # independent solver used to get phases for the smaller tori
    if L<=16:
        col,ix,mat=sites(3,L)
        def sign(t):
            ys=[]
            for c in (0,1):
                y,_=solve(mat[c],[int(bool(t&encode(v))) for v in col[c]])
                if y is None:return 0
                ys+= [xormul(encode(v) for i,v in enumerate(col[1-c]) if y>>i&1)]
            w=xormul(ys)
            assert power(w,1)==t
            return (-1)**Q(w)
    for a in radii:
        O=(0,0,0)
        side=sphere(L,O,a)
        choices=[neigh(L,v) for v in side]
        sy={w:power(encode(w),p-1) for c in choices for w in c}
        image={w:encode(w) for w in sy}
        base=xormul(encode(v) for v in side)
        assert power(base,p-1)==0
        hist=Counter()
        for w in product(*choices):
            if xormul(sy[v] for v in w)==0:
                hist[xormul(image[v] for v in w)]+=1
        cases={}
        for b in radii:
            centers=set(c for w in sy for c in sphere(L,w,b))
            for c in centers:
                s=xormul(encode(x) for x in sphere(L,c,b))
                if s in hist:
                    assert s not in cases
                    cases[s]=(c,b)
        assert set(hist)-{0}==set(cases)
        counts=Counter()
        for s,ncopies in hist.items():
            w=power(1,a-1)
            if s:
                c,b=cases[s]
                w ^= power(encode(c),b-1)
                mode='same' if b==a else 'other'
            else:
                mode='one'
            assert power(w,1)==s^base
            sig=(-1)**Q(w)
            if L<=16:assert sig==sign(s^base)
            counts[mode,sig]+=ncopies
            c6+=Fraction(ncopies*sig,2 if s else 1)
        out.append(dict(radius=a,raw_bonds=6**6,
                        multiplicities=sorted([k,s,c] for (k,s),c in counts.items())))
    r=L.bit_length()-1
    if L>=8:
        assert cyc[4]==3 and cyc[6]==22
        assert c6==-27-3*r
    rec=dict(L=L,volume=n,cycles_per_site=[str(cyc[k]) for k in [4,6]],stars=out,
             z6_per_site=str(c6),z6=str(c6*n))
    print(rec,flush=True)
    return rec

def build():
    if not __debug__:raise RuntimeError('assertions required')
    raw=[sparse(L) for L in (4,8)]
    print(raw,flush=True)
    return dict(sparse=raw,extension=[extensions(L) for L in (4,8,16,32)])

if __name__=='__main__':save('Uniform193',build())
