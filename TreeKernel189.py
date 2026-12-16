"""Tree-bond Pfaffian minors for the infinite square-lattice background.
Integer directed walks, rational truncation bound, no floating eigenvalues.
NumPy is used only for arrays of arbitrary-precision Python integers.
"""
from functools import lru_cache
from fractions import Fraction as F
from math import prod
from itertools import product

def grid(R):
    return sorted(((x,y) for x in range(-R,R+1) for y in range(-R,R+1)
                 if abs(x)+abs(y)<=R), key=lambda p:(abs(p[0])+abs(p[1]),p))
def spanning(pts,yfirst=False):
    tree=[]
    for x,y in pts:
        if not(x or y):continue
        if x and (not y or not yfirst):
            q=x-1 if x>0 else x+1
            tree.append(((min(x,q),y),(max(x,q),y)))
        else:
            q=y-1 if y>0 else y+1
            tree.append(((x,min(q,y)),(x,max(q,y))))
    return tree
def darts(edges):
    arr=[]
    for p,q in edges:
        d=(q[1]-p[1])
        assert d in (0,1) and q[0]-p[0]==1-d
        arr.extend(((p,d),(q,d+2)))
    return arr
def relative(p,q):
    (x,y),i=p
    (u,v),j=q
    a,b=u-x,v-y
    for _ in range(i):
        a,b=b,-a
    return ((a+b,a-b,(j-i)%4),(-1 if j<i else 1))

def walk_kernel(t,ds,digits):
    import numpy as np
    assert F(0)<=t<=F(1,4)
    keys={relative(i,j)[0] for i in ds for j in ds}
    p,q=t.numerator,t.denominator
    unit=10**digits
    N=0
    tail=F(3,1)/(1-3*t)
    while tail*unit>=1:
        N+=1
        tail*=3*t
    N=max(1,N)
    values={k:0 for k in keys}
    old=np.zeros((4,1,1),dtype=object)
    old[0,0,0]=1
    pw=1
    for n in range(1,N+1):
        shift=np.zeros((4,n+1,n+1),dtype=object)
        shift[0,1:,1:]=old[0]
        shift[1,1:,:n]=old[1]
        shift[2,:n,:n]=old[2]
        shift[3,:n,1:]=old[3]
        # The sign is changed exactly across the 0/3 angle cut.
        a,b,c,d=shift
        old=[a+b-d,a+b+c,b+c+d,-a+c+d]
        for k in keys:
            u,v,f=k
            z=0
            if (u+n)%2==0 and max(abs(u),abs(v))<=n:
                z=old[f][(u+n)//2,(v+n)//2]
                assert isinstance(z,int)
            values[k]=q*values[k]+pw*z
        pw*=p
    # K=tI-(1-t^2)*sum_{n>=1}t^{n-1} B^n, truncate, round toward zero.
    den=q**(N+1)
    fixed={}
    for k,z in values.items():
        raw=(p*q**N*int(k==(0,0,0))-(q*q-p*p)*z)*unit
        fixed[k]=(1 if raw>=0 else -1)*(abs(raw)//den)
    def entry(i,j):
        k,w=relative(i,j)
        return w*fixed[k]
    return [[entry(i,j) for j in ds] for i in ds],N

def skew(K):
    S=[[v*(-1 if i%2 else 1) for v in K[i^1]] for i in range(len(K))]
    assert all(S[i][j]==-S[j][i] for i in range(len(K)) for j in range(len(K)))
    return S

def pf_minor(S):
    @lru_cache(None)
    def pf(mask):
        if not mask:return 1
        i=(mask&-mask).bit_length()-1
        row=S[i]
        rest=mask^(1<<i)
        total=0
        bit=rest
        sign=1
        while bit:
            t=bit&-bit
            j=t.bit_length()-1
            if row[j]:
                total+=sign*row[j]*pf(rest^t)
            bit-=t
            sign=-sign
        return total
    return pf

def moments(pts,edges,K,unit=1):
    n=len(pts)
    assert len(edges)==n-1
    pf=pf_minor(skew(K))
    ids={v:1<<i for i,v in enumerate(pts)}
    marks=[ids[u]^ids[v] for u,v in edges]
    co=[0]*(1<<n)
    seen=set()
    for i in range(1<<len(edges)):
        source=mask=0
        for j,b in enumerate(marks):
            if (i>>j)&1:
                source^=b
                mask|=3<<(2*j)
        assert source not in seen
        seen.add(source)
        co[source]=pf(mask)*unit**(len(edges)-i.bit_count())
    return co
def walsh(co):
    v=co.copy()
    stride=1
    while stride<len(v):
        for j in range(0,len(v),2*stride):
            for i in range(j,j+stride):
                v[i],v[i+stride]=v[i]+v[i+stride],v[i]-v[i+stride]
        stride*=2
    return v

def background(pts,t,digits=53,yfirst=False):
    if len(pts)==1:return [1,1],F(0),dict(degree=0,digits=digits)
    tree=spanning(pts,yfirst)
    K,N=walk_kernel(t,darts(tree),digits)
    L=len(tree)
    scale=10**digits
    f=moments(pts,tree,K,scale)
    assert f[0]==scale**L
    weights=walsh(f)
    assert min(weights)>0
    # Each individual kernel entry has error <2/scale. Both entries
    # are bounded by 13. Pfaffian expansion gives this uniform bound.
    assert F(13)>t+3/(1-3*t)+F(2,scale)
    pf_bound=F(2*L*prod(range(1,2*L,2))*13**(L-1),scale)
    err=(1<<L)*pf_bound*f[0]/min(weights)
    assert err<1
    return weights,err,dict(degree=N,digits=digits,relative_bound=str(err),
                             nearest=str(F(f[3],f[0])),pf_error=str(pf_bound))
if __name__=='__main__':
    from time import perf_counter
    t=F(109,500)
    for R in (1,2):
        s=perf_counter()
        w,err,r=background(grid(R),t)
        print(R,r['degree'],float(F(r['nearest'])),float(err),round(perf_counter()-s,3),flush=True)
