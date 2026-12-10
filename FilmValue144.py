"""Rigorous finite-tube Perron boxes for the isotropic Ising film.

Run with numpy and python-flint. Floats generate a candidate vector only.
"""
from fractions import Fraction
from pathlib import Path
import json

import numpy as np
from flint import arb, ctx, fmpq


def ball(x):
    v = Fraction(x)
    return arb(fmpq(v.numerator, v.denominator))


def endpoint(x):
    m, e = x.man_exp()
    return Fraction(int(m)) * Fraction(2)**int(e)


def outward(x, digits=15):
    scale = 10**digits
    lo, hi = endpoint(x.lower())*scale, endpoint(x.upper())*scale
    return [lo.numerator//lo.denominator, -((-hi.numerator)//hi.denominator)]


def count_disagreements(w,n,wrap,wrap_y):
    bits=w*n
    ids=np.arange(2**bits,dtype=np.uint32)
    diff=np.zeros(len(ids),dtype=np.uint8)
    edges=[]
    for j in range(n):
        for i in range(w):
            a=j*w+i
            if i+1<w: edges.append((a,a+1))
            elif wrap_y: edges.append((a,j*w))
            if j+1<n: edges.append((a,a+w))
            elif wrap: edges.append((a,i))
    for a,b in edges:
        diff+=(((ids>>a)^(ids>>b))&1).astype(np.uint8)
    return diff,len(edges)


def trial(nbits,diff):
    # Dividing out powers of 1+t gives a more stable transfer.
    ratio=391/609
    row=ratio**diff
    v=np.ones(len(diff))
    for step in range(300):
        z=v*row
        for i in range(nbits):
            pairs=z.reshape(-1,2,2**i)
            left,right=pairs[:,0,:].copy(),pairs[:,1,:].copy()
            pairs[:,0,:]=left+ratio*right
            pairs[:,1,:]=right+ratio*left
        z/=z.max()
        if np.max(np.abs(z-v))<4e-15: break
        v=z
    else:
        raise RuntimeError('trial vector did not stabilise')
    return [int(a) for a in np.rint(z*2**50).astype(np.int64)]


def tube(w,n,wrap=False,wrap_y=False):
    diff,edges=count_disagreements(w,n,wrap,wrap_y)
    b=w*n
    v=trial(b,diff)
    assert min(v)>0
    # The numerator of exp(K sum ss') is 609 (agree) or 391
    # (disagree) after extracting a common cosh(K)/500 per bond.
    lateral=[609**(edges-j)*391**j for j in range(edges+1)]
    z=[den*lateral[j] for den,j in zip(v,diff)]
    for i in range(b):
        half=2**i
        for start in range(0,len(z),2*half):
            for j in range(start,start+half):
                left,right=z[j],z[j+half]
                z[j],z[j+half]=609*left+391*right,391*left+609*right
    lo=hi=0
    for j in range(1,len(z)):
        if z[j]*v[lo]<z[lo]*v[j]: lo=j
        if z[j]*v[hi]>z[hi]*v[j]: hi=j
    def fraction(j):return Fraction(z[j],v[j])
    low,high=fraction(lo),fraction(hi)
    t=ball(Fraction(109,500))
    factor=(1-t*t).rsqrt()/500
    shift=(edges+b)*factor.log()
    p=ball(low).log().union(ball(high).log())+shift
    # This is the unnormalised sum over all 2^b spins, including entropy.
    return p,{'w':w,'n':n,'periodic_x':wrap,'periodic_y':wrap_y,'transverse_edges':edges,'longitudinal_edges':b,
              'min_ratio':str(low),'max_ratio':str(high),'log_perron_1e15':outward(p)}


def main():
    ctx.prec=192
    rows=[];films=[]
    t=ball(Fraction(109,500))
    K=t.atanh()
    for w,ns in [(2,(7,8,9)),(3,(4,5,6))]:
        values={}
        for n in ns:
            values[n],row=tube(w,n)
            rows.append(row)
            print('tube',w,n,row['log_perron_1e15'],flush=True)
        h=1-2*t+4*t*t
        a=h-t if w==2 else h+(t*t-(t**4+8*t*t).sqrt())/2
        disc=(a*a-4*t*t).sqrt()
        c=(1-t*t)/disc
        r=2*t/(a+disc)
        for n in ns[1:]:
            periodic,wraprow=tube(w,n,True)
            rows.append(wraprow)
            slope=(values[n]-values[n-1])/w
            err=2*w*K*K*c*c*r**(2*(n-2))/(1-r*r)
            cut=slope+err
            seam=values[n]/(w*n)+K/n
            lower=outward(slope)[0]; upper_cut=outward(cut)[1];upper_tile=outward(seam)[1]
            upper_wrap=outward(periodic/(w*n))[1]
            row={'w':w,'n':n,'slope_1e15':outward(slope),'error_1e15':outward(err),
                 'cut_upper_1e15':upper_cut,'seam_upper_1e15':upper_tile,
                 'periodic_upper_1e15':upper_wrap,
                 'p_film_1e15':[lower,min(upper_cut,upper_tile,upper_wrap)]}
            films.append(row)
            print('film',row,flush=True)
    data={'t':'109/500','precision_bits':ctx.prec,'tube':rows,'film':films}
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')


if __name__=='__main__':
    main()
