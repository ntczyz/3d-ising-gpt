"""Recover all coefficients from one exact Gaussian-integer spin sum, no primes."""
import csv
from pathlib import Path
import numpy as np
from Quartet95 import geometry


def transform(a):
    a=a.copy()
    k=1
    while k<len(a):
        view=a.reshape(-1,2*k)
        u,v=view[:,:k],view[:,k:]
        add=u+v
        v[:]=u-v
        u[:]=add
        k*=2
    return a


def gaussian_mul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c


def gaussian_pow(z,n):
    out=(1,0)
    for _ in range(n): out=gaussian_mul(out,z)
    return out


def exact(v,L):
    cx,cy=geometry(L)
    area=L*L
    sy=[gaussian_mul(gaussian_pow((1,v),area-k),gaussian_pow((1,-v),k))
        for k in range(area+1)]
    sx=np.array([(1+v)**(area-k)*(1-v)**k for k in range(area+1)],dtype=object)
    real,imag=np.array(sy,dtype=object).T
    weight=sx[cx]*(1-2*((cx+cy)//2%2))
    a,b=transform(weight*real[cy]),transform(weight*imag[cy])
    rr=transform(a*a-b*b)
    ri=transform(2*a*b)
    assert not any(rr%len(a)) and not any(ri%len(a))
    rr=(rr//len(a))[::-1]
    ri=(ri//len(a))[::-1]
    hr,hi=transform(rr),transform(ri)
    assert sum(rr*hi+ri*hr)==0
    return sum(rr*hr-ri*hi)


if __name__=="__main__":
    v=1<<33
    packed,remainder=divmod(exact(v,4),2**48)
    assert remainder==0
    base=v**4
    digits=[]
    while packed:
        coeff=packed%base
        if 2*coeff>base: coeff-=base
        digits.append(coeff)
        packed=(packed-coeff)//base
    with Path(__file__).with_name("Quartet95.csv").open() as f:
        recorded=[int(r["coefficient"]) for r in csv.DictReader(f)]
    assert digits==recorded
    print(len(digits),"signed coefficients recovered from integer base 2^132")
