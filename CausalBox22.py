"""Grow the finite cubic-lattice causal past along y, sweeping xz planes."""
from fractions import Fraction
from functools import lru_cache
import numpy as np
from mpmath import iv

def correlation(w,h,depth,x,y,d,a=1557854,b=10**6):
    # Coupling lower approximation exp(2K)=a/b. Two spin assignments for
    # the marked pair share all powers-of-two rescalings. No error on pin masks.
    n=w*(depth+1)
    assert 1<=n<=20 and d in (0,1) and 0<=x<w-1 and 0<=y<h-1
    size=1<<n; ids=np.arange(size,dtype=np.int32); root=w*depth+x
    @lru_cache(None)
    def diff(i,j):return ((ids>>i)^(ids>>j))&1!=0
    lo=np.full((2,size),1<<40,dtype=np.int64);hi=lo.copy()
    for row in range(h):
        if row:
            for i in range(n):
                present=(i//w<depth or row-1<y or (row-1==y and i%w<x))
                aa,bb=(a,b) if present else (1,1)
                for arr,ceil in [(lo,0),(hi,aa+bb-1)]:
                    mat=arr.reshape(2,-1,2,1<<i)
                    l,r=mat[:,:,0,:].copy(),mat[:,:,1,:].copy()
                    mat[:,:,0,:]=(aa*l+bb*r+ceil)//(aa+bb)
                    mat[:,:,1,:]=(bb*l+aa*r+ceil)//(aa+bb)
        for i in range(n):
            for k in (1,w):
                if k==1 and (i%w==w-1 or (i//w==depth and (row>y or (row==y and i%w>=x+(d==1))))):continue
                if k==w and i+w>=n:continue
                mask=diff(i,i+k)
                lo[:,mask]=(lo[:,mask]*b)//a
                hi[:,mask]=(hi[:,mask]*b+a-1)//a
        if row==y:
            mask=(ids>>root)&1!=0
            lo[:,mask]=0; hi[:,mask]=0
        if row==y+d:
            target=root+int(d==0)
            for spin in (0,1):
                mask=((ids>>target)&1)!=spin
                lo[spin,mask]=0; hi[spin,mask]=0
        m=int(hi.max()); assert 0<m<=1<<40
        shift=max(0,40-m.bit_length())
        lo<<=shift; hi<<=shift
    same=int(lo[0].sum()); diffmass=int(hi[1].sum())
    return Fraction(same-diffmass,same+diffmass)
def check_orientation():
    from itertools import product
    w,h,depth,x,y=2,3,1,0,1
    pts=list(product(range(w),range(h),range(-depth,1)))
    labels={p:i for i,p in enumerate(pts)}
    for d in (0,1):
        a,b=1557854,10**6
        es=[]
        for p in pts:
            for j in range(3):
                q=tuple(t+int(k==j) for k,t in enumerate(p))
                if q in labels and (*p[::-1],j)<(0,y,x,d):
                    es.append((labels[p],labels[q]))
        s,t=labels[x,y,0],labels[x+(d==0),y+(d==1),0]
        masses=[0,0]
        powers=[a**(len(es)-k)*b**k for k in range(len(es)+1)]
        for word in range(1<<len(pts)):
            k=sum(((word>>i)^(word>>j))&1 for i,j in es)
            masses[((word>>s)^(word>>t))&1]+=powers[k]
        actual=Fraction(masses[0]-masses[1],sum(masses))
        lower=correlation(w,h,depth,x,y,d)
        assert lower<=actual<lower+Fraction(1,10**7)

if __name__=='__main__':
    check_orientation()
    from CausalPerron17 import certified
    # First reproduce the old 2x2x2 test with different sweep direction.
    for d in range(2):
        new=correlation(2,2,1,0,0,d)
        assert abs(new-certified(2,2,1,0,0)[d])<Fraction(1,10**8)
    iv.dps=40
    K=iv.mpf('0.221654626');q=iv.exp(2*K)
    assert q>iv.mpf(1557854)/10**6
    t=(q-1)/(q+1)
    ans=[]
    for d in (0,1):
        c=correlation(5,13,3,2,7,d)
        ans.append(c)
        print(d,c,float(c),flush=True)
    p=iv.log(2)+3*(iv.log((1+q)/2)-K)+sum(iv.log(1+t*r.numerator/r.denominator) for r in ans)
    print('bulk lower bound',p,flush=True)
    assert p>iv.mpf('0.77737195136818')

