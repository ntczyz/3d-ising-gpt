"""Finite graph comparison for s=sech(h)^2. No roots approximated.
We record the Taylor series in y=s/4, for which the integer paired
numerator and denominator have particularly simple recurrences."""
from itertools import combinations
from math import prod
from fractions import Fraction as F
from functools import lru_cache
import random

@lru_cache(maxsize=None)
def lucas(n):
    if n<2:return (2-n,)
    a,b=lucas(n-1),lucas(n-2)
    return tuple((a[j] if j<len(a) else 0)-(b[j-1] if j else 0) for j in range(n//2+1))

def paired(n,edge,qs,sets):
    w=[[(0)]*(n//2+1) for _ in range(len(sets)+1)]
    factors=[(1<<i|1<<j,a,b) for (i,j),(a,b) in zip(edge,qs)]
    # One representative from each pair related by global reversal.
    for x in range(1<<(n-1)):
        m=min(x.bit_count(),n-x.bit_count())
        t=prod(a if (x&mask).bit_count()==1 else b for mask,a,b in factors)
        w[0][m]+=t
        for r,mask in enumerate(sets,1):
            if (x&mask).bit_count()%2:w[r][m]+=2*t
    rows=[]
    for y in w:
        L=[0]*(n//2+1)
        for k,v in enumerate(y):
            for j,p in enumerate(lucas(n-2*k)): L[k+j]+=v*p
        rows.append(L)
    return rows

def series(Z,D,M):
    # u_m = [y^m] D/Z times Z(0)^m. Z(0)>0 and D(0)=0.
    powers=[Z[0]**i for i in range(len(Z))]
    a=[0]
    for m in range(1,M+1):
        t=powers[m-1]*D[m] if m<len(D) else 0
        a.append(t-sum(Z[j]*a[m-j]*powers[j-1] for j in range(1,min(m+1,len(Z)))))
    return a

def test(n,E,q,sets,M):
    Z,*N=paired(n,E,q,sets)
    for mask,D in zip(sets,N):
        a=series(Z,D,M)
        for m,v in enumerate(a):
            if v<0:return dict(n=n,E=E,q=q,mask=mask,Z=Z,D=D,order=m,coefficient=str(F(v,(4*Z[0])**m)))
    return None

def trials(total=400,top=10):
    rng=random.Random(196)
    for r in range(total):
        n=rng.randrange(2,top+1)
        E=[(rng.randrange(i),i) for i in range(1,n)]
        E+= [e for e in combinations(range(n),2) if e not in E and rng.random()<0.2]
        q=(rng.choice([(1,2),(9,10),(1,10),(2,3),(1,4)]),)*len(E) if r%2==0 else tuple(rng.choice([(1,2),(9,10),(1,10),(2,3),(1,4),(99,100),(1,200)]) for _ in E)
        sets=[(1<<i)|(1<<j) for i,j in combinations(range(n),2)]
        t=test(n,E,q,sets,24)
        if t:return r,t
    return total,None
if __name__=='__main__':
    print(trials())
