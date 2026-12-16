"""One planar directed-edge kernel. Real half-angle gauge, no complex
roundoff. A finite path D supplies 2*len(D) rows and columns. The last
coefficient returned below is the spin correlation with sources dD.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from Trace189 import identity,add,mul,trace

def solve(A,B):
    # Exact simultaneous solution. Only a finite test harness needs this.
    n=len(A)
    rows=[list(map(F,u+v)) for u,v in zip(A,B)]
    for i in range(n):
        j=next(k for k in range(i,n) if rows[k][i])
        rows[i],rows[j]=rows[j],rows[i]
        a=rows[i][i]
        rows[i]=[u/a for u in rows[i]]
        for k,row in enumerate(rows):
            if k!=i and row[i]:
                rows[k]=[u-row[i]*v for u,v in zip(row,rows[i])]
    return [row[n:] for row in rows]

def turn(a,b):
    if (a[1]!=b[0]) or (b[1]==a[0]):return 0
    if abs(a[2]-b[2])==3:return -1
    return 1

def newton(K,j):
    if j==0:return [F(1)]
    p=K
    t=[F(0)]
    out=[F(1)]
    for m in range(1,j+1):
        t.append(trace(p)*(-1)**(m+1))
        out.append(sum(t[i]*out[m-i] for i in range(1,m+1))/F(2*m))
        if m<j:p=mul(p,K)
    return out

class Kernel:
    def __init__(self,w,h,weights):
        self.w=w
        self.h=h
        self.n=w*h
        self.edges=[]
        darts=[]
        for i in range(self.n):
            for d,m in ((0,1),(1,w)):
                if d==0 and i%w==w-1:continue
                if i+m>=self.n:continue
                self.edges.append((i,i+m))
                darts.extend(((i,i+m,d),(i+m,i,d+2)))
        self.edge_index={x:i for i,x in enumerate(self.edges)}
        self.weights=[F(t) for t in weights]
        r=[t for t in self.weights for _ in range(2)]
        n=len(darts)
        assert len(r)==n
        B=[[turn(i,j) for j in darts] for i in darts]
        M=[[int(i==j)-B[i][j]*r[j] for j in range(n)] for i in range(n)]
        D=[[int(i==j)*r[j]-B[i][j] for j in range(n)] for i in range(n)]
        self.kernel=solve(M,D)
        assert mul(M,self.kernel)==D
    def mask(self,D):
        a=0
        for i in D:
            u,v=self.edges[i]
            a^=(1<<u)^(1<<v)
        return a
    def tagged(self,D):
        ix=[j for i in D for j in (2*i,2*i+1)]
        A=[[self.kernel[i][j] for j in ix] for i in ix]
        return newton(A,len(D))
    def line(self,mask):
        assert mask.bit_count()%2==0
        # A spanning tree, x first on the path to 0.
        D=[]
        for i in range(self.n-1,0,-1):
            if mask>>i&1:
                j=i-1 if i%self.w else i-self.w
                D.append(self.edge_index[j,i])
                mask^=(1<<i)^(1<<j)
        assert not mask
        return D
    @lru_cache(None)
    def spin(self,mask):
        return self.tagged(self.line(mask))[-1] if mask.bit_count()%2==0 else F(0)
    def enumeration(self):
        u=[F(0)]*(1<<self.n)
        for bits in range(1<<self.n):
            u[bits]=prod(1+t*(-1 if (bits>>a^bits>>b)&1 else 1)
                         for t,(a,b) in zip(self.weights,self.edges))
        for i in range(self.n):
            for j in range(1<<self.n):
                if j>>i&1:
                    k=j^(1<<i)
                    u[k],u[j]=u[k]+u[j],u[k]-u[j]
        return [x/u[0] for x in u]
    def eigen(self,m):
        # Only used to check against brute-force rings. m is the power of s.
        even=tuple(i for i in range(1<<self.n) if i.bit_count()%2==0)
        f=[{i:self.spin(i) for i in even}]
        a=[F(1)]
        for k in range(2,m+1,2):
            v={i:sum((self.spin(i^j)*f[(k-j.bit_count())//2][j]
                   for j in even if 0<j.bit_count()<=k),F(0)) for i in even}
            a.append(v[0])
            for i in even:
                v[i]-=sum(a[j]*f[k//2-j][i] for j in range(1,k//2+1))
            assert v[0]==0
            f.append(v)
        return [a[k//2] if not k%2 else F(0) for k in range(m+1)]
