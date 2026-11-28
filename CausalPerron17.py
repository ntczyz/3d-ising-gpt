"""One-edge bulk pressure lower bounds from finite lexicographic pasts."""
import math
import numpy as np

def check_small_box():
    """Independent enumeration of all 256 spin states, without layer updates."""
    from fractions import Fraction
    a,b=1557854,10**6
    edges=[(0,1),(0,2),(1,3),(2,3),(0,4),(1,5),(2,6),(3,7)]
    numerical=certified(2,2,1,0,0)
    for target,lower in zip([(4,5),(4,6)],numerical):
        same=diff=0
        for state in range(256):
            def unlike(edge):
                i,j=edge
                return ((state>>i)^(state>>j))&1
            k=sum(map(unlike,edges))
            mass=a**(len(edges)-k)*b**k
            if unlike(target): diff+=mass
            else: same+=mass
        true=Fraction(same-diff,same+diff)
        assert lower<=true<lower+Fraction(1,10**8)
        edges.append(target)

def certified(w,h,depth,x,y):
    from fractions import Fraction
    from mpmath import iv
    a,b=1557854,10**6
    assert Fraction(a,b)<sum(Fraction(443309252,10**9)**i/math.factorial(i) for i in range(13))
    n=w*h
    assert n<=20
    # max 2^40 before transitions, giving products < 2^63 and sums <= 2^60.
    size=1<<n
    ids=np.arange(size,dtype=np.int32)
    center=y*w+x
    bonds=[(i,i+d) for i in range(n) for d,ok in [(1,i%w<w-1),(w,i<n-w)] if ok]
    def mismatch(edge):
        u,v=edge
        return (((ids>>u)^(ids>>v))&1).astype(bool)
    def horizontal(lo,hi,edges):
        for edge in edges:
            mask=mismatch(edge)
            lo[mask]=(lo[mask]*b)//a
            hi[mask]=(hi[mask]*b+a-1)//a
    def rescale(lo,hi):
        m=int(hi.max())
        assert 0<m<=1<<40
        shift=40-(m.bit_length())
        if shift>0:
            lo<<=shift
            hi<<=shift
    lo=np.full(size,1<<40,dtype=np.int64)
    hi=lo.copy()
    horizontal(lo,hi,bonds)
    for z in range(depth):
        rescale(lo,hi)
        for i in range(n):
            for arr,ceil in [(lo,0),(hi,a+b-1)]:
                blocks=arr.reshape(-1,2,1<<i)
                l,r=blocks[:,0,:].copy(),blocks[:,1,:].copy()
                blocks[:,0,:]=(a*l+b*r+ceil)//(a+b)
                blocks[:,1,:]=(b*l+a*r+ceil)//(a+b)
        if z+1<depth: horizontal(lo,hi,bonds)
    horizontal(lo,hi,[e for e in bonds if e[0]<center])
    out=[]
    for d in [1,w]:
        edge=(center,center+d)
        assert edge in bonds
        mask=mismatch(edge)
        pp=int(lo[~mask].sum()); mm=int(hi[mask].sum())
        out.append(Fraction(pp-mm,pp+mm))
        horizontal(lo,hi,[edge])
    return out

def audit_bound():
    from mpmath import iv
    iv.dps=40
    c=[certified(4,5,5,x,y)[d] for x,y,d in [(1,3,0),(2,2,1)]]
    k=iv.mpf('0.221654626')
    q=iv.exp(2*k)
    t=(q-1)/(q+1)
    p=iv.log(2)+3*(iv.log((q+1)/2)-k)
    for r in c:
        p+=iv.log(1+t*int(r.numerator)/int(r.denominator))
    print('one-edge certified correlation lower bounds',c,flush=True)
    print('bulk pressure lower bound',p,flush=True)
    assert p>iv.mpf('0.77711146987058')

if __name__=='__main__':
    check_small_box()
    audit_bound()


