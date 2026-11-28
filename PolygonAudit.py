"""Count translation classes by anchoring the lexicographically least vertex.

The order on integer array indices agrees with lexicographic spatial order
on the explored box. Visiting the origin last and ordering its two incident
neighbors removes the two possible orientations without dividing counts.
"""
import numpy as np
from numba import njit
from mpmath import iv

@njit
def visit(x,y,z,p,n,first,origin,limit,stride,occupied,counts):
    for axis in range(3):
        delta = 1 if axis==0 else (stride if axis==1 else stride*stride)
        for sign in (-1,1):
            q = p+sign*delta
            if q==origin:
                if n>=3 and first<p:
                    counts[n+1] += 1
                continue
            if q<origin or occupied[q] or n+1>=limit:
                continue
            a = x+(sign if axis==0 else 0)
            b = y+(sign if axis==1 else 0)
            c = z+(sign if axis==2 else 0)
            if abs(a)+abs(b)+abs(c)>limit-n-1:
                continue
            occupied[q]=True
            visit(a,b,c,q,n+1,q if n==0 else first,origin,limit,stride,occupied,counts)
            occupied[q]=False

def audit(limit):
    stride = 2*limit+3
    occupied = np.zeros(stride**3,dtype=np.bool_)
    origin = len(occupied)//2
    counts = np.zeros(limit+1,dtype=np.int64)
    visit(0,0,0,origin,0,-1,origin,limit,stride,occupied,counts)
    return {i:int(n) for i,n in enumerate(counts) if n}

def pressure_bound(counts, contact=False):
    iv.dps = 45
    K = iv.mpf('0.221654626')
    q = iv.exp(2*K)
    t = (q-1)/(q+1)
    p = iv.log(2)+3*(iv.log((q+1)/2)-K)
    for k,count in counts.items():
        penalty = iv.mpf(0)
        for j,m in counts.items():
            if j<=k:
                exponent = iv.mpf(k*j*m)*(1 if j==k else 2)/3
                penalty += exponent*iv.log(1+t**j)
        p += count*iv.log(1+t**k*iv.exp(-penalty))
    if contact:
        # Each added shape is two unit faces sharing one vertex (7 sites).
        # There are 30 shapes/site and 7*30 through a site. Order these
        # after all simple polygons; halve same-species conflicts by Jensen.
        # Sum V-E over intersections; the only positive cycle ranks occur
        # for the animal's two constituent squares (see ContactGas5.md).
        penalty = sum((iv.mpf(13*j*m)/3 + (2 if j==4 else 0))*iv.log(1+t**j)
                      for j,m in counts.items())
        penalty += 735*iv.log(1+t**8)
        p += 30*iv.log(1+t**8*iv.exp(-penalty))
    return p

if __name__=='__main__':
    counts = audit(18)
    print(counts)
    assert list(counts.values())==[3,22,207,2412,31754,452640,6840774,108088232]
    lower = pressure_bound(counts)
    assert lower > iv.mpf('0.77661643')
    print(lower)
    with_contacts = pressure_bound(counts,contact=True)
    assert with_contacts > iv.mpf('0.77672943')
    print(with_contacts)
