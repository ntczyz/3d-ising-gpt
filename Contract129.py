from functools import cache
from math import expm1, log1p, sqrt
from fractions import Fraction

def solver(nv, edges):
    @cache
    def splits(v):
        chunks=[]
        s=v
        while True:
            t=v^s
            edges_cut=sum(((s>>i)&(t>>j)&1)+((s>>j)&(t>>i)&1) for i,j in edges)
            chunks.append((s,t,edges_cut))
            if not s: break
            s=(s-1)&v
        return chunks

    @cache
    def ground(v):
        # Number of assignments with zero disagreements on the induced edges.
        return sum(k==0 for s,t,k in splits(v))

    full=(1<<nv)-1
    def exact(w): return sum(w**k for _,_,k in splits(full))
    def approximate(w,n):
        @cache
        def value(v,k):
            if k==n: return ground(v)
            return sqrt(sum(w**((1<<k)*c)*value(s,k+1)*value(t,k+1) for s,t,c in splits(v)))
        return value(full,0)
    return exact,approximate

if __name__=="__main__":
    es=[(i,i^(1<<d)) for i in range(8) for d in range(3) if not(i>>d)&1]
    ex,app=solver(8,es)
    merge=lambda i: 0 if i==0 else i-1
    eq,aq=solver(7,[(merge(i),merge(j)) for i,j in es])
    w=Fraction(16,25)
    corr=2*eq(w)/ex(w)-1
    assert corr==Fraction(2869821369,11795709881)
    for n in range(1,7):
        val=2*aq(float(w),n)/app(float(w),n)-1
        bound=2*expm1(8*log1p(float(w)**(1<<n))/(1<<n))
        assert abs(val-float(corr))<=bound+1e-14
        print(n,f'{val:.14f}',f'{abs(val-float(corr)):.3g}',f'{bound:.3g}')
