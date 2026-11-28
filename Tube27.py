"""Free-column pressure increments at a fixed decimal K, including the x-only stage."""
from fractions import Fraction

from time import perf_counter
import numpy as np
from numba import njit, prange, set_num_threads
from mpmath import iv

iv.dps = 60
K=iv.mpf('0.221654626')
set_num_threads(8)


@njit(parallel=True, cache=True)
def horizontal(nstates, endpoints, values, offset):
    out=np.empty(nstates)
    for i in prange(nstates):
        d=0
        for j in range(len(endpoints)):
            a,b=endpoints[j]
            d += 1-2*(((i>>a)^(i>>b))&1)
        out[i]=values[offset+d]
    return out


@njit(parallel=True, cache=True)
def evolve(v, h, n, plus, minus):
    w=v.copy()
    # Mask for the fixed representative bit is implemented by reversal.
    if n == 1:
        return (plus*v+minus*v)*h
    for bit in range(n):
        step=1<<bit
        for index in prange(len(w)//2):
            i=np.int64(index)
            if bit==n-1:
                a=i
                b=len(w)-1-i
            else:
                a=(i//step)*(2*step)+i%step
                b=a+step
            l,r=w[a],w[b]
            w[a]=plus*l+minus*r
            w[b]=minus*l+plus*r
    for i in prange(len(w)):
        w[i]*=h[i]
    return w


def endpoints_iv(x):
    return np.nextafter(float(x.a),-np.inf),np.nextafter(float(x.b),np.inf)


def exact_float(x):
    f=Fraction.from_float(float(x))
    return iv.mpf(f.numerator)/f.denominator


def prism(pts,stage):
    start=perf_counter()
    n=len(pts)
    edges=[]
    for a,(x,y) in enumerate(pts):
        for b in range(a):
            xx,yy=pts[b]
            if abs(xx-x)+abs(yy-y)==1:
                if stage=='x' and ((x,y)==(0,0) or (xx,yy)==(0,0)) and y!=yy:
                    continue
                edges.append((a,b))
    e=len(edges)
    lo,hi=np.array([endpoints_iv(iv.exp(K*i)) for i in range(-e,e+1)]).T
    args=((1<<(n-1)),np.array(edges,dtype=np.int64).reshape(-1,2))
    h=horizontal(*args,lo,e)
    ep,em=endpoints_iv(iv.exp(K)),endpoints_iv(iv.exp(-K))
    def app(v,h,side): return evolve(v,h,n,ep[side],em[side])
    v=np.ones(len(h))
    for it in range(45):
        nxt=app(v,h,0)
        nxt/=nxt.max()
        err=np.max(np.abs(nxt/v-1))
        v=nxt
        if err<2e-12: break
    assert np.min(v)>1e-18 and np.max(v)<=1
    # Each output path has n multiplies and n adds, then h multiplication
    # and final ratio division. Positive, normal intermediates. Compensate
    # relative binary64 rounding globally after supplying directed inputs.
    eps=iv.mpf(1)/2**52
    low=exact_float(np.min(app(v,h,0)/v))/(1+eps)**(2*n+2)
    h=horizontal(*args,hi,e)
    high=exact_float(np.max(app(v,h,1)/v))/(1-eps)**(2*n+2)
    result=iv.log(iv.mpf([low.a,high.b]))
    print(n,stage,it,round(perf_counter()-start,2),result,flush=True)
    return result


if __name__=='__main__':
    def past(rows):
        return [(x,-j) for j,(a,b) in enumerate(rows) for x in range(a,b+1)]
    px=past([(-5,-1),(-5,1),(-4,1),(-4,0)])
    py=past([(-3,-1),(-3,2),(-3,2),(-3,2),(-1,0)])
    x=prism(px+[(0,0)],'x')-prism(px,'old')
    y=prism(py+[(0,0)],'xy')-prism(py+[(0,0)],'x')
    assert (x+y).a>iv.mpf('0.77749749466378').b
    print('x+chain',x,'y',y,'sum',x+y,flush=True)
