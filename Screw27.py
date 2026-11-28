"""Sparse transfer for the rank-two periodic quotient h=(a,b,c) of Z^3."""
import math
import sys
from fractions import Fraction
import numpy as np
from mpmath import iv
from numba import njit, prange, set_num_threads
set_num_threads(3)
iv.dps=50

@njit(parallel=True)
def step(v,w,a,b,c,side):
    n=len(v)
    out=np.empty_like(v)
    for i in prange(n):
        k=((i>>(a-1))&1)+((i>>(b-1))&1)
        j=2*i
        if j<n:
            u=v[j]; z=v[j+1]
        else:
            u=v[2*n-1-j]; z=v[2*n-2-j]
        l=w[k]*u
        r=w[3-k]*z
        if side:
            toward=np.inf if side>0 else -np.inf
            out[i]=np.nextafter(np.nextafter(l,toward)+np.nextafter(r,toward),toward)
        else:
            out[i]=l+r
    return out

def exact_iv(y):
    f=Fraction.from_float(float(y))
    return iv.mpf(f.numerator)/f.denominator

def solve(a,b,c,steps):
    assert 0<a<b<c and math.gcd(math.gcd(a,b),c)==1
    K=iv.mpf('0.221654626')
    weights=[iv.exp((3-2*k)*K) for k in range(4)]
    low=np.array([np.nextafter(float(w.a),-np.inf) for w in weights])
    high=np.array([np.nextafter(float(w.b),np.inf) for w in weights])
    v=np.ones(1<<(c-1))
    for i in range(steps):
        u=step(v,low,a,b,c,0)
        if i%24==23:
            rr=u/v
            if math.log(rr.max()/rr.min())<2e-10:
                break
        v=u/u[0]
    lo=np.nextafter(np.min(step(v,low,a,b,c,-1)/v),-np.inf)
    hi=np.nextafter(np.max(step(v,high,a,b,c,1)/v),np.inf)
    assert np.min(v)>0 and np.isfinite(hi)
    print((a,b,c),i+1,iv.log(iv.mpf([exact_iv(lo).a,exact_iv(hi).b])),flush=True)

def check_periodic_trace():
    # At exp(K)=2, multiply by 2 per bond, giving integer weights 4 and 1.
    a,b,c,H=2,3,4,11
    mat=np.zeros((1<<c,1<<c),dtype=object)
    for i in range(1<<c):
        for s in range(2):
            k=sum(((i>>(d-1))&1)!=s for d in (a,b,c))
            mat[i,((i<<1)+s)%len(mat)]=4**(3-k)
    direct=sum(4**sum(((bits>>j)^(bits>>((j+d)%H)))&1==0
                       for j in range(H) for d in (a,b,c)) for bits in range(1<<H))
    assert np.trace(np.linalg.matrix_power(mat,H))==direct
    v=np.arange(1,1+(1<<(c-1)),dtype=float)
    full=np.concatenate((v,v[::-1]))
    actual=step(v,np.array([64.,16.,4.,1.]),a,b,c,0)
    assert np.array_equal(actual,(mat@full)[:len(v)])

if __name__=='__main__':
    check_periodic_trace()
    if len(sys.argv)==5: solve(*map(int,sys.argv[1:]))
    else:
        for a,b,c in [(17,21,22),(18,22,23),(19,23,24),(20,24,25)]:
            solve(a,b,c,480)

