"""Spatial moments from exact local time traces, with periodic time."""
from functools import cache
from sympy import Matrix, eye
from fractions import Fraction as Q

def orbits(t):
    groups={}
    for a in range(1<<t):
        bits=tuple((a>>i)&1 for i in range(t))
        key=min(v[i:]+v[:i] for v in (bits,bits[::-1]) for i in range(t))
        groups.setdefault(key,[]).append(bits)
    return list(groups.values())

def kernel(a,b,h,q,mod=0):
    # Product diag(1,h^(2-a-b)) V(q), ending in a trace.
    A,B,C,D=1,0,0,1
    for u,v in zip(a,b):
        w=h**(2-u-v)
        A,B,C,D=A+B*w*q,A*q+B*w,C+D*w*q,C*q+D*w
        if mod:A,B,C,D=(j%mod for j in (A,B,C,D))
    return (A+D)**2 if not mod else (A+D)**2%mod

def spatial(t,h,q,p=0):
    groups=orbits(t)
    rows=[]
    for g in groups:
        a=g[0]
        wt=h**(2*sum(a))*q**sum(i!=j for i,j in zip(a,a[1:]+a[:1]))
        row=[wt*sum(kernel(a,b,h,q,p) for b in v) for v in groups]
        rows.append([e%p for e in row] if p else row)
    return rows

def certify(t,p=1009):
    h=pow(4,-1,p);q=pow(2,-1,p)
    rows=spatial(t,h,q,p); n=len(rows)
    v=[1]+[0]*(n-1)
    mom=[]
    for k in range(2*n):
        v=[sum(a*b for a,b in zip(row,v))%p for row in rows]
        mom.append(v[0])
    # Full Hankel order via Gaussian elimination, allowing row swaps.
    H=[mom[i:i+n] for i in range(n)]
    rank=0;det=1
    for col in range(n):
        j=next((j for j in range(rank,n) if H[j][col]),None)
        if j is None:continue
        if j!=rank:H[j],H[rank]=H[rank],H[j];det=-det
        pivot=H[rank][col];det=det*pivot%p
        for j in range(rank+1,n):
            c=H[j][col]*pow(pivot,-1,p)%p
            H[j]=[(a-c*b)%p for a,b in zip(H[j],H[rank])]
        rank+=1
    det=det%p if rank==n else 0
    print(t,n,rank,det,flush=True)
    return rank,det

def direct(t,n):
    from itertools import product
    q=Q(1,2);h=q*q
    M=Matrix(spatial(t,h,q))
    spatial_answer=(M**(n+1))[0,0]
    if n==1:
        from Quintic53 import matrices
        # For a trace all spin sectors are needed, even the nonsymmetric ones.
        sites=5; edges=[(0,j) for j in range(1,5)]
    elif n==2:
        sites=8; edges=[(0,j) for j in (2,3,4,5)]+[(1,j) for j in (4,5,6,7)]
    else:raise ValueError(n)
    d=[h**(2*s.bit_count()-sum((s>>i)&(s>>j)&1 for i,j in edges)) for s in range(1<<sites)]
    if t==2:
        longitudinal=sum(da*db*q**(2*(a^b).bit_count()) for a,da in enumerate(d) for b,db in enumerate(d))
    else:
        V=Matrix([[da*q**(a^b).bit_count() for b in range(1<<sites)] for a,da in enumerate(d)])
        longitudinal=(V**t).trace()
    assert spatial_answer==longitudinal
if __name__=='__main__':
    for t in range(1,11):certify(t)
    for t,n in ((2,1),(2,2),(3,1),(4,1)):direct(t,n)
