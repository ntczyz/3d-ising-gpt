"""Independent finite-graph and temperature checks for the mod-4 reduction.
Integer polynomial determinants use the permutation expansion by rows.
No external packages.  python -B proof212/Test212.py
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations
from math import comb
import ast
from fractions import Fraction

def check(name,n,edges):
    e=len(edges)
    assert e>=n and all(i<j<n for i,j in edges) and len(set(edges))==e
    neigh=[set() for _ in range(n)]
    edge=[]
    for i,j in edges:
        neigh[i].add(j);neigh[j].add(i)
        edge.append((1<<i)|(1<<j))
    Z=[0]*(2*e+1)
    for mask in range(1<<e):
        parity=0
        y=mask
        while y:
            parity^=edge[(y&-y).bit_length()-1]
            y &= y-1
        if parity==0: Z[2*mask.bit_count()]+=1

    @lru_cache(None)
    def det(rows,cols):
        if rows==0: return (1,)
        i=(rows&-rows).bit_length()-1
        res=[0]*(2*rows.bit_count()+1)
        for j in neigh[i]|{i}:
            if (cols>>j)&1==0: continue
            sign=(-1)**((cols&((1<<j)-1)).bit_count())
            minor=det(rows^(1<<i),cols^(1<<j))
            for k,v in enumerate(minor):
                if i==j:
                    res[k]+=sign*v
                    res[k+2]+=sign*v*(len(neigh[i])-1)
                else: res[k+1]+=sign*v
        return tuple(res)
    cycles=[]
    def walk(p):
        for j in neigh[p[-1]]:
            if j==p[0] and len(p)>2 and p[1]<p[-1]: cycles.append(p)
            elif j>p[0] and j not in p: walk(p+(j,))
    for i in range(n): walk((i,))
    full=(1<<n)-1
    proj=list(det(full,full))
    for c in cycles:
        comp=full ^ sum(1<<i for i in c)
        for j,v in enumerate(det(comp,comp)):
            proj[len(c)+j]-=2*v
    def pref(p):
        t=[0]*(2*e+1)
        for k in range(e-n+1):
            for i,v in enumerate(p):
                t[i+2*k]+=v*comb(e-n,k)*(-1)**k
        return t
    assert all((a-b)%4==0 for a,b in zip(Z,pref(proj)))
    raw=pref(det(full,full))
    missed=[i for i in range(2*e+1) if (Z[i]-raw[i])%4]
    print(name,'edges',e,'cycles',len(cycles),'first uncorrected failure in w',missed[:1])
    det.cache_clear()

check("C4",4,[(0,1),(1,2),(2,3),(0,3)])
check("K5",5,list(combinations(range(5),2)))
check("K33",6,[(i,j) for i in range(3) for j in range(3,6)])
check("cube",8,[(i,j) for i,j in combinations(range(8),2) if (i^j).bit_count()==1])
check("square torus 3",9,[(i,j) for i,j in combinations(range(9),2) if i%3==j%3 or i//3==j//3])

# Do not reuse a generated Ising coefficient. Only read the published data.
src=(Path(__file__).resolve().parents[1]/"proof209"/"Check209.py").read_text("utf8")
table=next(n for n in ast.walk(ast.parse(src)) if isinstance(n,ast.List)
           and len(n.elts)==23 and isinstance(n.elts[0],ast.Constant))
F=list(map(Fraction,ast.literal_eval(table)))
N=2*len(F)
# Compute CT log of (1+z)^3 Phi(sqrt(z)/(1+z)) by a different expansion.
L=[Fraction(0)] + [Fraction(3*(-1)**(n-1),n) for n in range(1,N+1)]
for k in range(1,N+1):
    r=comb(2*k,k)*sum(comb(k,i)**2*comb(2*i,i) for i in range(k+1))
    for n in range(k,N+1):
        L[n]-=Fraction(r*comb(n+k-1,n-k)*(-1)**(n-k),2*k)
for n in range(2,N+1,4): L[n]+=Fraction(4,n)
high=[]
for n in range(1,N+1):
    err=(F[n//2-1] if n%2==0 else 0)-L[n]
    assert err.denominator%2==1 and err.numerator%4==0
    if err.numerator%8: high.append(n)
print("log(G / corrected A) in 4 Z_(2) to",N,"first failures mod8", high[:10])
