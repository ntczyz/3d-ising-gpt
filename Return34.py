"""Dihedral orbit decomposition of free 3x3 Walsh return paths."""

import numpy as np
from sympy.polys.matrices import DomainMatrix
from sympy import GF, Matrix
from Hidden31 import EDGES
from functools import reduce
from operator import xor

KEEP=186
NEAR={3,6,9,36,72,192,288,384}
def coord(x,k):
    i,j=divmod(x,3)
    if k>=4: i,j=j,i
    for _ in range(k%4): i,j=j,2-i
    return 3*i+j
def coord_mask(x,k):
    return sum(1<<coord(i,k) for i in range(9) if x&(1<<i))
def orbit(x):
    return sorted({coord_mask(x,k) for k in range(8)})
ORB=sorted({min(orbit(x)) for x in range(512) if x.bit_count()%2==0})
Q=[r for r in ORB if r&~KEEP]
P=[r for r in ORB if r&~KEEP==0]
TWO=[r for r in Q if r.bit_count()==2]
H=[[0]*13 for _ in range(512)]
for j in range(1<<12):
    H[reduce(xor,(e for k,e in enumerate(EDGES) if (j>>k)&1),0)][j.bit_count()]+=1
def entry(s,r):
    row=[sum(H[s^u][d] for u in orbit(r)) for d in range(13)]
    return [0]*s.bit_count()+row
def polys(xs):
    return ' + '.join(f'{c}t^{i}' for i,c in enumerate(xs) if c)
def series(seq,origin,end=34,number=96,p=101,t=2):
    def val(s,r):
        return sum(c*pow(t,k,p) for k,c in enumerate(entry(s,r)))%p
    start=np.array([val(s,origin) for s in seq],dtype=np.int64)
    out=np.array([val(end,s) for s in seq],dtype=np.int64)
    A=np.array([[val(s,r) for r in seq] for s in seq],dtype=np.int64)
    ans=[]
    v=start
    for n in range(number):
        ans.append(int(out @ v)%p)
        v=(A@v)%p
    return ans
def rank(seq,t):
    d=len(seq)
    a=series(seq,0,number=2*d-1,p=101,t=t)
    h=Matrix(d,d,lambda i,j:a[i+j])
    mat=DomainMatrix.from_Matrix(h).convert_to(GF(101))
    return mat.rank(),int(mat.det())%101
def trunc(seq,j,D=32):
    ep=lambda s,r: np.array(entry(s,r),dtype=object)
    conv=lambda a,b:np.convolve(a,b)[:D+1]
    pad=lambda a:np.array([int(x) for x in a]+[0]*max(0,D+1-len(a)),dtype=object)[:D+1]
    a=[pad(ep(s,0)) for s in seq];ret=[]
    arcs=[[ep(s,r) for r in seq] for s in seq]
    ex=[ep(34,r) for r in seq]
    for k in range(j):
        ret.append(sum(conv(x,y) for x,y in zip(ex,a)))
        a=[sum(conv(x,y) for x,y in zip(ar,a)) for ar in arcs]
    return ret
if __name__=='__main__':
    print('D4 reps',len(ORB),'P',P,'Q',len(Q),'two',TWO)
    for k in [(3,0),(3,3),(34,3)]: print(k,polys(entry(*k)))
    for seq in [[3],TWO,Q]:
        for t in [51, 34, 3]:
            print('ranks',len(seq),t,rank(seq,t))
    for family,d in [(TWO,5),(Q,42),(ORB,48)]:
        a=series(family,0,number=2*d-1,t=51)
        h=Matrix(d,d,lambda i,j:a[i+j])
        det=DomainMatrix.from_Matrix(h).convert_to(GF(101)).det()
        print('certified Hankel dimension and determinant mod 101',d,int(det)%101)
    qs=trunc(Q,5)
    for seq in [[3],TWO]:
        ps=trunc(seq,5)
        for i,(a,b) in enumerate(zip(qs,ps),1):
            print('diff',len(seq),i,[(j,k) for j,k in enumerate(a-b) if k][:2])


