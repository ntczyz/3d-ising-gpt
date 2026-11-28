"""Three-chain owner-class edge ablation at the near-critical same K."""
from fractions import Fraction as F
from functools import lru_cache
from math import log1p
import numpy as np
from PartitionDesign13 import OFF, A, B, D, plus, minus, mask_list

UNIT = 2**112
CLASSES = {5: 1, 6: 2, 7: 4}  # AC, BC, ABC; AB always stays

@lru_cache(None)
def sites(word, n):
    def hidden(n, off):
        k, r = divmod(n, len(word))
        x = tuple(off[i] + k*word.count(i) + word[:r].count(i) for i in range(3))
        return {x} if n%2 else {x, plus(minus(x, D[word[r-1]]), D[word[r]])}
    h, ports = {}, {}
    for i, off in enumerate(OFF):
        hidden_now = hidden(n, off)
        assert h.keys().isdisjoint(hidden_now)
        h.update(dict.fromkeys(hidden_now, 1<<i))
        outside = ({plus(p,d) for p in hidden(n-1,off) for d in D} |
                   {minus(p,d) for p in hidden(n+1,off) for d in D}) - hidden_now
        for p in outside:
            ports[p] = ports.get(p, 0) | (1<<i)
    ports = {p:v for p,v in ports.items() if v.bit_count() >= 2}
    assert h.keys().isdisjoint(ports)
    return h, ports

def retained(word,n,mask):
    h, ports = sites(word,n)
    return sorted(set(h) | {p for p,v in ports.items() if v in (3,7) or mask & CLASSES[v]})

def geometry(word,n,mask):
    l,r = retained(word,n,mask),retained(word,n+1,mask)
    h,p = sites(word,n)
    g,q = sites(word,n+1)
    edges = []
    for i,x in enumerate(l):
        for j,y in enumerate(r):
            if minus(y,x) not in D: continue
            if x in h and y in g:
                assert h[x] == g[y]
            elif x in p and y in q: continue
            else:
                own = h[x] if x in h else g[y]
                kind = q[y] if y in q else p[x]
                assert kind & own
                if own == 4 and not mask & CLASSES[kind]: continue
            edges.append((i,j))
    return len(l),len(r),tuple(edges)

@lru_cache(None)
def layer(l,r,edges,t,upper):
    ids = np.arange(1<<(l+r))
    counts = np.zeros(len(ids),dtype=object)
    counts[0] = 1
    for i,j in edges:
        counts=t.denominator*counts + t.numerator*counts[ids ^ (1<<(i+r)) ^ (1<<j)]
    small=counts.reshape(1<<l,1<<r)[np.ix_(mask_list(l),mask_list(r))]
    den=t.denominator**len(edges)
    return (small*UNIT+(den-1 if upper else 0))//den

def mul(a,b,upper):
    return (a@b + (UNIT-1 if upper else 0))//UNIT

def module(word,mask,t,upper):
    ops=[layer(*geometry(word,n,mask),t,upper) for n in range(1,13)]
    m=ops[0]
    for step in ops[1:]: m=mul(m,step,upper)
    return m

def rho(m,upper):
    active=np.flatnonzero(np.any(m != 0,axis=1))
    m=m[np.ix_(active,active)]
    v=np.ones(len(m),dtype=object)
    for _ in range(3): v=m@v
    assert min(v)>0
    return (max if upper else min)(F(int(x),int(y)*UNIT) for x,y in zip(m@v,v))

def bounds(mask,t,upper):
    a,b=(module(w,mask,t,upper) for w in (A,B))
    ab=mul(a,b,upper)
    return (rho(mul(mul(a,a,upper),mul(b,b,upper),upper),upper),
            rho(mul(ab,ab,upper),upper))

def endpoints():
    x=2*F(221654626,10**9)
    term=s=F(1)
    for i in range(1,27):
        term*=x/i
        s+=term
    hi=s+term*x/27/(1-x/28)
    grid=10**20
    for q in (F((s*grid).__floor__(),grid),F((hi*grid).__ceil__(),grid)):
        yield (q-1)/(q+1)

if __name__=='__main__':
    lo,hi=endpoints()
    for mask in range(8):
        u,v=bounds(mask,lo,False)
        U,V=bounds(mask,hi,True)
        ratios=(u/V,U/v)
        expected = mask in (2,3,4,7)
        assert (ratios[0] > 1) if expected else (ratios[1] < 1)
        print(mask, *(log1p(float(q-1))/432 for q in ratios),flush=True)

def split_sites(word,n,mask):
    h,p=sites(word,n)
    return [(x,tag) for x in retained(word,n,mask)
            for tag in ((1,2,4) if p.get(x)==7 else (0,))]

def projected_geometry(word,n,mask):
    left=split_sites(word,n,mask)
    right=split_sites(word,n+1,mask)
    h,p=sites(word,n)
    g,q=sites(word,n+1)
    edges=[]
    for i,(x,xt) in enumerate(left):
        for j,(y,yt) in enumerate(right):
            if minus(y,x) not in D or (x in p and y in q): continue
            if xt and xt!=g[y] or yt and yt!=h[x]: continue
            edges.append((i,j))
    return len(left),len(right),tuple(edges)

def projected_module(word,mask,t,upper,sectors):
    mat=None
    for n in range(1,13):
        l,r,edges=projected_geometry(word,n,mask)
        step=layer(l,r,edges,t,upper)
        mat=step if mat is None else mul(mat,step,upper)
        target=split_sites(word,n+1,mask)
        ports=[(i,tag) for i,(_,tag) in enumerate(target) if tag]
        if ports:
            assert len(ports)==3
            masks=mask_list(r)
            shift=[sum(1<<i for i,tag in ports if tag & pattern) for pattern in sectors]
            perms=[[masks.index(m ^ s) for m in masks] for s in shift]
            mat=sum(mat[:,indices] for indices in perms)
    return mat

def parity_test():
    lo,hi=endpoints()
    for geom in (4,7):
        for extra in range(4):
            sectors=(0,3)+tuple(x for i,x in enumerate((5,6)) if extra & (1<<i))
            results=[]
            for upper,t in ((False,lo),(True,hi)):
                a,b=(projected_module(w,geom,t,upper,sectors) for w in (A,B))
                ab=mul(a,b,upper)
                results.append((rho(mul(mul(a,a,upper),mul(b,b,upper),upper),upper),
                                rho(mul(ab,ab,upper),upper)))
            (u,v),(U,V)=results
            expected = (extra == 3 or (geom == 7 and extra == 0))
            assert (u > V) if expected else (U < v)
            print('parity',geom,sectors,*(log1p(float(q-1))/432 for q in (u/V,U/v)),flush=True)

if __name__=='__main__':
    parity_test()

