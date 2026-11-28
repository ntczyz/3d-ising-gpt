"""Certified Collatz bounds for free rectangular tubes at finite decimal K."""
from fractions import Fraction
import numpy as np
from mpmath import iv

iv.dps=50


def enclosure(x):
    return np.nextafter(float(x.a),-np.inf),np.nextafter(float(x.b),np.inf)


def tube(a,b,K):
    return prism([(x,y) for y in range(b) for x in range(a)],K)


def prism(points,K):
    n=len(points)
    states=np.arange(1<<n,dtype=np.int64)
    energy=np.zeros_like(states)
    for j in range(n):
        x,y=points[j]
        neighbors=[points.index(q) for q in [(x+1,y),(x,y+1)] if q in points]
        for k in neighbors:
            energy+=1-2*(((states>>j)^(states>>k))&1)

    energies,indices=np.unique(energy,return_inverse=True)
    dl,dh=np.array([enclosure(iv.exp(K*int(v))) for v in energies]).T
    dl,dh=dl[indices],dh[indices]
    plus=enclosure(iv.exp(K)); minus=enclosure(iv.exp(-K))

    def apply(v,side=None):
        def rnd(x):
            if side is None: return x
            return np.nextafter(x,-np.inf if side==0 else np.inf)
        i=0 if side is None else side
        w=v.copy()
        for bit in range(n):
            r=w.reshape(-1,2,1<<bit)
            l,h=r[:,0,:].copy(),r[:,1,:].copy()
            r[:,0,:]=rnd(rnd(plus[i]*l)+rnd(minus[i]*h))
            r[:,1,:]=rnd(rnd(minus[i]*l)+rnd(plus[i]*h))
        return rnd((dl if i==0 else dh)*w)
    v=np.ones(1<<n)
    for _ in range(55):
        w=apply(v)
        w=w/w.max()
        if np.max(abs(w/v-1))<2e-13:
            v=w
            break
        v=w
    assert np.all(np.isfinite(v)) and np.min(v)>0
    lo=np.nextafter(np.min(apply(v,0)/v),-np.inf)
    hi=np.nextafter(np.max(apply(v,1)/v),np.inf)
    def endpoint(y):
        f=Fraction.from_float(float(y))
        return iv.mpf(f.numerator)/f.denominator
    return iv.log(iv.mpf([endpoint(lo).a,endpoint(hi).b]))


if __name__=='__main__':
    K=iv.mpf('0.221654626')
    f=tube(3,3,K)
    g=tube(6,3,K)
    print('F33',f,'F63',g)
    print('seam bound',(2*g-3*f)/9)

    for width,depth,left in [(5,3,2),(6,3,2),(5,4,2),(4,5,1)]:
        past=[(x,y) for y in range(depth-1) for x in range(width)]
        past += [(x,depth-1) for x in range(left)]
        v=(left,depth-1)
        inc=prism(past+[v],K)-prism(past,K)
        print('past, width/depth/left',width,depth,left,inc)
