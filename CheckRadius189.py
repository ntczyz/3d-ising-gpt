"""All integer and rational checks in the absolute convergence argument.
Direct cyclically nonbacktracking verification uses fixed first direction.
"""
from math import comb
from fractions import Fraction as F
from collections import Counter
from Build189 import save

def ordinary(n):
    return comb(2*n,n)*sum(comb(n,k)**2*comb(2*k,k) for k in range(n+1))
def direct(n=14):
    d=[tuple(((-1)**j if k==j//2 else 0) for k in range(3)) for j in range(6)]
    # A fixed first direction has exactly one sixth of all walks.
    a={(1,0,0,0):1}
    raw=[1,0]
    cyc=[0,0]
    for length in range(2,n+1):
        b=Counter()
        for (x,y,z,i),v in a.items():
            for j,(u,w,l) in enumerate(d):
                if (i^j)==1:continue
                if abs(x+u)+abs(y+w)+abs(z+l)>n-length:continue
                b[x+u,y+w,z+l,j]+=v
        a=b
        raw.append(6*sum(a[0,0,0,i] for i in range(6)))
        cyc.append(raw[-1]-6*a[0,0,0,1])
    for k in range(2,n+1):
        assert raw[k]==cyc[k]+4*sum(5**(j-1)*cyc[k-2*j] for j in range(1,k//2+1))
        v=0
        if k%2==0:
            m=k//2
            for j in range(m+1):
                v+=ordinary(j)*comb(2*j+m-j,2*j)*(-5)**(m-j)
                if m>j:v-=ordinary(j)*comb(2*j+m-j-1,2*j)*(-5)**(m-j-1)
        assert raw[k]==v
    return raw,cyc

def run():
    raw,cyc=direct(18)
    x=F(99,500)
    c=F(25,24)
    r=x/c
    w=(x/(1+5*x*x))**2
    terms=[ordinary(i)*w**i for i in range(97)]
    assert all(0<=t<=36*w*s for s,t in zip(terms,terms[1:]))
    upper=sum(terms[:-1])+terms[-1]/(1-36*w)
    assert upper<F(143,100)
    bound=(1-5*x*x)/(1-x*x)*((1-x*x)/(1+5*x*x)*F(143,100)-1)
    assert bound<F(1,8)
    assert 1/(1-F(1,8)/(3*c))==c
    v=c/(48*x)
    value=(r+v)/(1-r*v)
    assert value==F(26701753,87243750)
    save('Radius',dict(w=str(w),sum_cap=str(upper),closed_bound=str(bound),r=str(r),
         nearest_bound=str(value),nonbacktracking=raw,cyclic=cyc))

if __name__=='__main__':
    if not __debug__: raise ValueError('assertions required')
    run()
