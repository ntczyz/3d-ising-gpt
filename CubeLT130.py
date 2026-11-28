"""Exact low-temperature bond correlations for a rectangular box.

Every coefficient is nonnegative during the transfer. Encode coefficients as digits
in a fixed power-of-two base greater than the number of spin configurations.
External bonds, when present, are individual edges to positive exterior spins.
"""
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path
import json


def cut_tables(ny,nz):
    area=ny*nz
    links=[]
    rim=[]
    for y in range(ny):
        for z in range(nz):
            i=y*nz+z
            if y+1<ny: links.append((i,i+nz))
            if z+1<nz: links.append((i,i+1))
            rim.extend([i]*sum((y==0,y+1==ny,z==0,z+1==nz)))
    dims=range(1<<area)
    inside=[sum(((s>>i)^(s>>j))&1 for i,j in links) for s in dims]
    side=[sum((s>>i)&1 for i in rim) for s in dims]
    return inside,side


def polys(nx,ny,nz,wired,degree=None):
    assert nx>=2 and nx%2==0
    v=nx*ny*nz
    bits=v+1
    area=ny*nz
    n=1<<area
    inside,side=cut_tables(ny,nz)
    planar=[h+(s if wired else 0) for h,s in zip(inside,side)]
    cap=[s.bit_count() if wired else 0 for s in range(n)]
    marker=((ny-1)//2)*nz+(nz-1)//2
    if degree is None:
        degree=3*v-(ny*nz+nx*nz+nx*ny)*(1 if not wired else -1)
    mask=(1<<((degree+1)*bits))-1
    digit=(1<<bits)-1
    b0=[(1<<(bits*(p+c)))&mask for p,c in zip(planar,cap)]
    def propagate(arr,which,marked=False):
        for i in range(area):
            gap=1<<i
            for base in range(0,n,2*gap):
                for u in range(base,base+gap):
                    v=u+gap
                    a,b=arr[u],arr[v]
                    if i==marker and marked:
                        arr[u],arr[v]=(b<<bits)&mask,(a<<bits)&mask
                    else:
                        arr[u],arr[v]=(a+(b<<bits))&mask,(b+(a<<bits))&mask
        arr[:]=[((a<<(bits*p))&mask) for a,p in zip(arr,which)]
    for _ in range(1,nx//2):
        propagate(b0,planar)
    def collect(marked):
        a=b0.copy()
        propagate(a,[0]*n,marked)
        # two identical half boxes meeting in the middle
        packed=sum(x*y for x,y in zip(a,b0))&mask
        return [(packed>>(i*bits))&digit for i in range(degree+1)]
    return collect(False),collect(True)


def correlation_series(z,d,order):
    out=[]
    for i in range(order+1):
        c=Fraction(z[i]-2*d[i]-sum(z[j]*out[i-j] for j in range(1,i+1)),z[0])
        out.append(c)
    return out


def record(nx,ny,nz,degree=None):
    out={}
    for wired in [False,True]:
        z,d=polys(nx,ny,nz,wired,degree)
        series=correlation_series(z,d, min(20,len(z)-1))
        if degree is None:
            assert sum(z)==1<<(nx*ny*nz)
            assert sum(d)==1<<(nx*ny*nz-1)
        name='wired' if wired else 'free'
        out[name]={'denominator': z, 'numerator':[x-2*y for x,y in zip(z,d)],'series':list(map(str,series))}
    f,w=(out[k]['series'] for k in ('free','wired'))
    first=next((i for i,(a,b) in enumerate(zip(f,w)) if a!=b),None)
    print((nx,ny,nz),'first difference',first,'free',f,'wired',w,flush=True)
    return out


if __name__=="__main__":
    results=record(4,3,3)
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,separators=(',',':')),encoding='utf-8')
