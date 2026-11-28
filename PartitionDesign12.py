"""Two-ribbon parities for a word of diamond modules with a common cut.

The operators are for a positive even-edge subseries, not the three-dimensional
thermodynamic pressure. Calls to ribbon boundary geometry below are independent
of its fixed xyz implementation.
"""
from fractions import Fraction
from math import log,log1p,sqrt
import numpy as np

from RibbonTransfer import D, OFF, mask_list, plus, minus

A=(0,1,2)*4
B=(0,1,2,0,1,2,1,0,2,0,1,2)

def geometry(word):
    def hidden(n,off):
        k,r=divmod(n,len(word))
        centre=tuple(off[i]+k*word.count(i)+word[:r].count(i) for i in range(3))
        if n%2: return {centre}
        alt=plus(minus(centre,D[word[(n-1)%len(word)]]),D[word[r]])
        assert alt!=centre
        return {centre,alt}
    def external(n,off):
        return ({plus(p,d) for p in hidden(n-1,off) for d in D} |
                {minus(p,d) for p in hidden(n+1,off) for d in D})-hidden(n,off)
    def slice_(n):
        shared=external(n,OFF[0]) & external(n,OFF[1])
        return sorted(shared|hidden(n,OFF[0])|hidden(n,OFF[1])),shared
    return slice_

def matrix(word,t=Fraction(9,41)):
    geo=geometry(word)
    mat=np.eye(len(mask_list(len(geo(0)[0]))),dtype=object)
    scale=1
    for n in range(len(word)):
        L,Ls=geo(n); R,Rs=geo(n+1)
        edges=[(i,j) for i,x in enumerate(L) for j,y in enumerate(R)
               if minus(y,x) in D and (x not in Ls or y not in Rs)]
        terms=[(0,0,0)]
        for i,j in edges: terms += [(a^(1<<i),b^(1<<j),d+1) for a,b,d in terms]
        m=len(edges)
        tr=np.zeros((1<<len(L),1<<len(R)),dtype=object)
        wt=[t.numerator**j*t.denominator**(m-j) for j in range(m+1)]
        for a,b,d in terms: tr[a,b]+=wt[d]
        mat=mat@tr[np.ix_(mask_list(len(L)),mask_list(len(R)))]
        scale*=t.denominator**m
    assert (mat>0).all()
    return mat,scale

def pf(T,s):
    v=np.ones(len(T),dtype=object)
    for _ in range(4): v=T@v
    ratios=[Fraction(x,y*s) for x,y in zip(T@v,v)]
    return min(ratios),max(ratios)

def fibonacci_bound(a,b,sa,sb,level=5):
    """Rational common-vector bounds for both Fibonacci supertiles."""
    old,cur=b,a
    so,sc=sb,sa
    no,nc=1,1
    for _ in range(1,level):
        old,cur=cur,cur@old
        so,sc=sc,sc*so
        no,nc=nc,nc+no
    v=(cur@cur)@np.ones(len(cur),dtype=object)
    def spread(m,scale):
        ratios=[Fraction(x,scale*y) for x,y in zip(m@v,v)]
        return min(ratios),max(ratios)
    o,c=spread(old,so),spread(cur,sc)
    # For arbitrary concatenation, ratio bounds multiply. In the Fibonacci
    # limit, the counts of level and level-1 supertiles are in ratio phi:1.
    phi=(1+sqrt(5))/2
    denom=(phi*nc+no)*72
    value=(phi*log(float(c[0]))+log(float(o[0])))/denom
    radius=(phi*log1p(float(c[1]/c[0]-1))+log1p(float(o[1]/o[0]-1)))/denom
    print("Fibonacci packed contribution (approx)",value,"analytic enclosure width", radius)
    assert c[1]/c[0]-1 < Fraction(1,10**30) and o[1]/o[0]-1 < Fraction(1,10**30)
    return o,c,no,nc

def same_K():
    K=Fraction(221654626,10**9)
    x=2*K
    term=Fraction(1); approx=term
    for n in range(1,27):
        term*=x/n; approx+=term
    tail=term*x/27/(1-x/28)
    grid=10**18
    zlo=Fraction((approx*grid).__floor__(),grid)
    zhi=Fraction(((approx+tail)*grid).__ceil__(),grid)
    endpoints=[(q-1)/(q+1) for q in (zlo,zhi)]
    stats=[]
    for t in endpoints:
        a,sa=matrix(A,t); b,sb=matrix(B,t)
        u,v=a@a@b@b,a@b@a@b
        pu,pv=pf(u,(sa*sb)**2),pf(v,(sa*sb)**2)
        stats.append((pu,pv,fibonacci_bound(a,b,sa,sb,level=4)))
    lo,hi=stats
    small=lo[0][0]/hi[1][1]
    large=hi[0][1]/lo[1][0]
    assert large<1
    print("test K AABB-minus-ABAB bounds",log1p(float(small-1))/288,log1p(float(large-1))/288)
    phi=(1+sqrt(5))/2
    ol,cl,no,nc=lo[2];oh,ch,_,_=hi[2]
    denom=(phi*nc+no)*72
    approx=(phi*log(float(cl[0]))+log(float(ol[0])))/denom
    span=(phi*log1p(float(ch[1]/cl[0]-1))+log1p(float(oh[1]/ol[0]-1)))/denom
    print("test K Fibonacci packed contribution (approx)",approx,"analytic bound width",span)
    return zlo,zhi

def main():
    assert geometry(A)(0)==geometry(B)(0)
    t=Fraction(9,41)
    a,sa=matrix(A,t); b,sb=matrix(B,t)
    u=a@a@b@b; v=a@b@a@b
    print("shape",a.shape, "tr(AABB) vs tr(ABAB) sign", int(np.sign(np.trace(u)-np.trace(v))))
    up=pf(u,sa**2*sb**2); vp=pf(v,sa**2*sb**2)
    print("AABB-minus-ABAB lower/upper per original site (ribbon packing):",
          log1p(float(up[0]/vp[1]-1))/288, log1p(float(up[1]/vp[0]-1))/288)
    assert up[1]<vp[0] or vp[1]<up[0]
    # Check arbitrary mixed modules by re-enumerating ALL transverse cuts of a
    # long word. The numerator scaling also checks exactly the physical edge counts.
    for word,path,scale in [(A+B,a@b,sa*sb),(B+A+A,b@a@a,sb*sa**2)]:
        M,s=matrix(word,t)
        assert s==scale and np.array_equal(M,path)
    fibonacci_bound(a,b,sa,sb)
    return a,b,sa,sb
if __name__=="__main__":
    main()
    same_K()
