"""Independent finite box check for half-column elimination and memory truncation."""
from fractions import Fraction as F
from itertools import product

from mpmath import iv
from functools import lru_cache

def branch(p,q,s,first):
    left,right=(1,1) if first else (q*p+1-p,p+q*(1-p))
    a,b=left*q**s,right*q**(2-s)
    return a/(a+b),a+b

def hidden_weight(fields,m,q):
    weight=1
    for j,s in enumerate(fields):
        lo=max(0,j-m)
        # At an interior reset take uniform incoming odds. The transition
        # into the first reset site may be dropped since uniform is invariant.
        p=F(1,2)
        for u in fields[lo:j]: p,_=branch(p,q,u,False)
        _,factor=branch(p,q,s,j==0)
        weight*=factor
    return weight

def finite_box(h=4):
    q=F(25,16); configs=list(product((0,1),repeat=h))
    @lru_cache(None)
    def horizontal(f,m):
        return hidden_weight(f,m,q)
    result=[0]*(h+1)
    for a in configs:
        for b in configs:
            old=q**sum(s[i]==s[i+1] for s in (a,b) for i in range(h-1))
            f=tuple(a[i]+b[i] for i in range(h))
            for m in range(h+1):
                result[m]+=old*horizontal(f,m)**2
    # Direct spin enumeration by free 2x2 layers (compared to hiding columns).
    states=list(product((0,1),repeat=4))
    H=[q**sum(s[i]==s[j] for i,j in [(0,1),(0,2),(1,3),(2,3)]) for s in states]
    row=H[:]
    T=[[q**sum(a==b for a,b in zip(s,r)) for r in states] for s in states]
    for i in range(1,h):
        row=[H[j]*sum(w*r[j] for w,r in zip(row,T)) for j in range(16)]
    assert result[h]==sum(row)
    iv.dps=35
    K=iv.log(iv.mpf(25)/16)/2
    for m,r in enumerate(result):
        frac=r/result[h]
        err=abs(iv.log(iv.mpf(frac.numerator)/frac.denominator))/(4*h)
        assert err<K*(iv.mpf(9)/41)**m
    print('2x2x4 exact full partition and all five truncation bounds passed')
    K=iv.mpf('0.221654626')
    t=(iv.exp(2*K)-1)/(iv.exp(2*K)+1)
    for m in [9,18]:
        print(m,'per-site pressure memory error upper bound',K*t**m)
if __name__=='__main__': finite_box()

