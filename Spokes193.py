"""Actual three-dimensional torus test. Never enumerate the 2^(6*(L/2-1))
marked subsets. Compute the entire kernel of their source-syndrome map by rank,
and its quadratic phase by testing a basis and every pair of basis vectors.
"""
from functools import reduce
from operator import xor
from Grid193 import rank,save
from Dyadic193 import solve,sites

def lattice(L):
    assert L>=4 and L&(L-1)==0
    N=L**3
    m=(1<<N)-1
    def root(step):
        w=step*L
        b=(1<<step)-1
        return m//((1<<w)-1)*b
    steps=[1,L,L**2]
    def rule(d):
        # Mask before/after crossing each periodic seam.
        arms=[]
        for k in steps:
            low=root(k)*(((1<<(k*d))-1)//((1<<k)-1))
            high=low << (k*(L-d))
            arms.append((k*d,k*(L-d),low,high,m^high,m^low))
        def hop(t):
            y=0
            for a,b,lo,hi,nhi,nlo in arms:
                y^=((t&nhi)<<a)^((t&hi)>>b)^((t&nlo)>>a)^((t&lo)<<b)
            return y
        return hop
    rules=[rule(1<<j) for j in range(L.bit_length()-2)]
    def power(t,a):
        assert 0<=a<L//2
        for j,r in enumerate(rules):
            if (a>>j)&1:t=r(t)
        return t
    def Q(y):
        # Count each physical forward edge once.
        t=y.bit_count()
        for k in steps:
            hi=root(k)<<(k*(L-1))
            e=((y&(m^hi))<<k)^((y&hi)>>(k*(L-1)))
            t+=(y&e).bit_count()
        return t&1
    def source(a):
        return [((1<<(s*a%L)*k)^ (1<<(((s*a%L)*k+1) if k!=1 else ((s*a+1)%L))))
                for k in steps for s in (1,-1)]
    return power,Q,source

def xormul(a):
    return reduce(xor,a,0)

def binary_brute(L,source):
    # Independent graph, direct solve on the two bipartite halves.
    color,ix,B=sites(3,L)
    def idx(p):return p[0]+L*(p[1]+L*p[2])
    def sign(t):
        v=[]
        for c in range(2):
            y,_=solve(B[c],[(t>>idx(p))&1 for p in color[c]])
            if y is None:return 0
            v.append(y)
        n=v[0].bit_count()+v[1].bit_count()
        for j,row in enumerate(B[0]):
            if v[1]>>j&1:n+=(row&v[0]).bit_count()
        return (-1)**n
    tests=0
    for a in range(1,L//2):
        v=source(a)
        for b in range(64):
            s=sign(xormul(w for j,w in enumerate(v) if b>>j&1))
            assert s==(1 if b==0 else -1 if b==63 and a&(a-1)==0 else 0),(L,a,b,s)
            tests+=1
    return tests

def check(L):
    power,Q,source=lattice(L)
    data=[source(a) for a in range(1,L//2)]
    cols=[power(t,L//2-1) for u in data for t in u]
    r=rank(cols)
    surviving=[a for a in range(1,L//2) if not xormul(cols[6*(a-1):6*a])]
    expected=[1<<j for j in range(L.bit_length()-2)]
    assert surviving==expected and r+len(surviving)==len(cols)
    ys=[power(3,a-1) for a in surviving]
    for i,(a,y) in enumerate(zip(surviving,ys,strict=True)):
        assert power(y,1)==xormul(source(a)) and Q(y)==1
        for z in ys[:i]:assert Q(y^z)==0
    direct=binary_brute(L,source) if L<=8 else 0
    row=dict(L=L,sites=L**3,marked=len(cols),rank=r,negative_generators=surviving,
             retained=2**len(surviving),basis_support=[x.bit_count() for x in ys],
             mixed_checks=len(ys)*(len(ys)-1)//2,direct_sums=direct)
    print(row,flush=True)
    return row

def build():
    assert __debug__
    return [check(L) for L in (4,8,16,32,64)]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    save('Spokes193',build())
