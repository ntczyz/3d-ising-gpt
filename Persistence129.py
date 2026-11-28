"""Physical branching probabilities, summed without Monte Carlo sampling."""
from functools import cache
from fractions import Fraction
from Nested129 import cuts

def persistence(s,maxdepth):
    @cache
    def mass(v,j):
        return sum(s**((1<<j)*k) for _,_,k in cuts(v))
    @cache
    def keep(v,j,left):
        if not left: return 1
        return sum(s**((1<<j)*k)*mass(a,j+1)*mass(b,j+1)*
                   (keep(a,j+1,left-1) if a&3==3 else keep(b,j+1,left-1))
                   for a,b,k in cuts(v) if a&3 in (0,3))/mass(v,j)**2
    c=Fraction(2869821369,11795709881)
    last=1
    for n in range(maxdepth+1):
        val=keep(255,0,n)
        err=2*s**(1<<n)/(1+s**(1<<n))*val
        assert val<=last and val-err<=c<=val
        extrap = val - s**(1<<(n-1))*(last-val) if n else val-err
        assert extrap<=c<=val
        print(n,float(val),float(val-c),float(err),float(c-extrap))
        last=val
if __name__=="__main__": persistence(Fraction(16,25),5)

