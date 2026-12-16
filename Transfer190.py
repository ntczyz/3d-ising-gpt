"""Heat-bath time expansion. No static correlation data used to solve.
All powers of t, including the forced ones, are kept explicit.
"""
from functools import cache
from math import comb
from itertools import combinations
from collections import defaultdict
from CheckOrbit190 import save,cubic,plane
from Orbit190 import canon
from Sweep190 import divide,powr,mul

def heat(D,N):
    # Each Walsh mode is obtained by actual division by the even polynomial.
    den=[comb(D,i) if i%2==0 else 0 for i in range(N+1)]
    odd=[comb(D,i) if i%2 else 0 for i in range(N+1)]
    h=divide(odd,den)
    a={m:[0]*(N+1) for m in range(1,D+1,2)}
    for p in range(1,N+1,2):
        for m in a:
            val=int(p==m)
            # even subset of size j paired with a fixed m-subset
            for j in range(2,min(D,p)+1,2):
                for i in range(max(0,j-(D-m)),min(m,j)+1):
                    z=j+m-2*i
                    val-=comb(m,i)*comb(D-m,j-i)*a[z][p-j]
            a[m][p]=val
            if m>p:assert not val
    assert all(h[i]==sum(comb(D,k)*a[k][i] for k in a) for i in range(N+1))
    return h,a

def solve(n,N,maxrun=None):
    D=2*n
    h,a=heat(D,N)
    def powers(u):
        return tuple((i,x) for i,x in enumerate(u) if x)
    terms={m:powers(v) for m,v in a.items() if any(v)}
    origin=(0,)*n
    root=(1,)+(0,)*(n-1)
    steps=[tuple(s if i==j else 0 for i in range(n)) for j in range(n) for s in (-1,1)]
    def normalize(A):
        k=canon(tuple(sorted(A)))
        return tuple(p+(0,)*(n-len(p)) for p in k)
    @cache
    def subsets(p):
        nb=tuple(tuple(x+y for x,y in zip(p,v)) for v in steps)
        return [(m,tuple(frozenset(r) for r in combinations(nb,m)),a) for m,a in terms.items()]
    @cache
    def boundary(m):
        return [(int(i==0)-v) for i,v in enumerate(powr(h,m))]
    def update(A,K):
        if len(A)>K:return {}
        v={(frozenset(),0):1}
        for k,p in enumerate(A):
            rem=len(A)-1-k
            cap=K-rem
            w=defaultdict(int)
            for (x,d),num in v.items():
                if not num:continue
                for m,S,co in subsets(p):
                    if d+m>cap:break
                    for y in S:
                        z=x^y
                        for c,b in co:
                            if d+c>cap:break
                            w[z,d+c]+=num*b
            v=w
        return v
    @cache
    def block(A,j,K,prior):
        # A is never empty. The empty component has zero effect in the difference.
        if not j:return tuple(boundary(len(A))[:K+1])
        ret=[0]*(K+1)
        if len(A)+2*(j-1)>K:return tuple(ret)
        nxt=defaultdict(int)
        for (B,d),num in update(A,K-2*(j-1)).items():
            if not num or not B:continue
            if j>1 and d+len(B)+2*(j-2)>K:continue
            run=0 if len(B)==2 or maxrun is None else prior+1
            if maxrun is not None and run>maxrun:continue
            if j==1:
                for i,val in enumerate(boundary(len(B))[:K-d+1]):ret[d+i]+=num*val
            else:
                nxt[normalize(B),d,run]+=num
        for (B,d,run),num in nxt.items():
            if not num:continue
            for i,val in enumerate(block(B,j-1,K-d,run)):ret[d+i]+=num*val
        return tuple(ret)
    rows=[]
    R=defaultdict(int)
    for m,S,co in subsets(origin):
        for B in S:
            z=B^frozenset((root,))
            if not z:continue
            for d,num in co:R[normalize(z),d]+=num
    for j in range((N+1)//2):
        val=[0]*(N+1)
        for (A,d),u in R.items():
            run=0 if len(A)==2 or maxrun is None else 1
            if (maxrun is not None and run>maxrun) or d+2*j>N:continue
            for k,b in enumerate(block(A,j,N-d,run)):val[d+k]+=u*b
        assert not any(val[:2*j+1]) and not any(val[::2])
        rows.append(val[2*j+1::2])
    result=[h[2*i+1]-sum(rows[j][i-j] for j in range(i+1)) for i in range((N+1)//2)]
    out=dict(h=h[1::2],local={k:v[1::2] for k,v in a.items()},increments=rows,
        answer=result,classes=block.cache_info().currsize)
    for f in (subsets,boundary,block):f.cache_clear()
    return out
def test(N):
    table={}
    for n in (1,2,3):
        cases={}
        for cap in [None,0,1,2,3]:
            z=solve(n,N,cap)
            print(n,cap,z['answer'],z['classes'],flush=True)
            cases[str(cap)]=z
        table[n]=cases
    # Compare only now.
    assert table[1]['None']['answer']==[1]+[0]*(N//2)
    assert table[2]['None']['answer']==plane(N)
    assert table[3]['None']['answer']==cubic()[:(N+1)//2]
    for n,cases in table.items():
        for k in range(4):
            for j,row in enumerate(cases[str(k)]['increments']):
                assert row[:k+1]==cases['None']['increments'][j][:k+1]
    save('Transfer' if N==9 else 'TransferLong',table)
if __name__=='__main__':
    import sys
    test(11 if '--long' in sys.argv else 9)
