"""Fixed-temperature enclosures of the full cubic observable using rational arithmetic."""
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
import json

def lower(x, scale=10**20):
    return F((x*scale)//1,scale)

def discrete(z,t):
    lam=(1-z)/(z*t)
    assert lam>8
    ratio=64/lam**2
    part=sum(F(comb(2*k,k)**2*4**k,1)/lam**(2*k+1) for k in range(61))
    hi=part+ratio**61/(lam*(1-ratio))
    loR=(1-lam**2/64)*hi+lam/32-1/(64*part)
    hiR=(1-lam**2/64)*part+lam/32-1/(64*hi)
    return [r/(z*z*t)-1/z-1 for r in (loR,hiR)]

def bounds(t):
    z=1-12*t
    a=1+t*t-4*t*(1-t*t)
    disc=a*a-4*t*t
    scale=10**30
    root_lo=F(isqrt(int(disc*scale**2)),scale)
    h=2/(a+root_lo)
    c=(1-t*t)/root_lo
    Q=(6*t)**4/(1-6*t)
    L=lower((1-Q)**6*(1-t*t)**18)
    assert 0<L<1 and h*h*z<1 and (1+8*t)*z<1
    lo=t*L*discrete(lower(L*z),t)[0]
    hi=t*(discrete(z,t)[1]+c*c*h*h*z/(1-h*h*z)
          -(1+8*t)**2*z/(1-(1+8*t)*z))
    assert 0<lo<hi
    return dict(t=str(t),lambda_value=12,scale=10**12,
                scaled_F_lower=int(lo*10**12),scaled_F_upper=-((-hi*10**12)//1))

rows=[bounds(F(1,n)) for n in (1000,10000,100000)]
Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf-8')
print(rows)
