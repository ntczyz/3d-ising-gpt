"""Exact high-temperature transfer on a free 4 by 3 cross-section.
Integer Taylor coefficients through t^26. No input from a spectral formula."""
import numpy as np
from math import comb
from collections import Counter

N=26
W,H=4,3
masks=np.array([k for k in range(1<<(W*H)) if k.bit_count()%2==0],dtype=int)
pop=np.array([int(k).bit_count() for k in masks])
def site(x,y): return 1<<(x+y*W)
root=site(1,1)^site(2,1)
edges=[site(x,y)^site(x+i,y+j) for y in range(H) for x in range(W)
       for i,j in ((0,1),(1,0)) if x+i<W and y+j<H]
perm=[(masks^e)//2 for e in edges]
chi=(masks^root)//2

def D(v):
    w=v.copy()
    for p in perm:
        w[1:]+=w[:-1,p]
    return w
def V(v):
    out=np.zeros_like(v)
    for k in range(0, W*H+1,2):
        out[k:,pop==k]=v[:N+1-k,pop==k]
    return out
def div(a,s):
    assert s[0]==1
    w=a.copy()
    for j in range(1,N+1):
        for k in range(1,j+1):
            if s[k]:
                w[j]-=s[k]*w[j-k]
    return w
def dot(a,b):
    out=np.zeros(N+1,dtype=object)
    for j in range(N+1):
        out[j]=sum(a[k] @ b[j-k] for k in range(j+1))
    return out

v=np.zeros((N+1,len(masks)),dtype=object)
v[0,0]=1
for step in range(N//2+2):
    nxt=V(D(v))
    alpha=nxt[:,0].copy()
    prev=v
    v=div(nxt,alpha)
assert np.array_equal(v,prev)
left=D(v)
den=dot(left,v)
u=div(dot(left,v[:,chi]),den)
u2=np.convolve(u,u)[:N+1]
f=v[:,chi]
row=[]
print("exact free 4x3 tube, infinite length; series through",N)
print("u odd coefficients 1..7",list(u[1:8:2]))
for j in range(10):
    value=div(dot(left[:,chi],f),den)-u2
    assert not any(value[:2*j]) and value[2*j]==1
    assert value[2*j+2]==3*j*j+2*j-1
    row.append(value[2*j+8])
    if j < 9:
        f=div(V(D(f)),alpha)
print("normalized eighth-order row",row)
difference=sum((-1)**j*comb(9,j)*row[j] for j in range(10))
print("ninth finite difference with sign of constant term",difference)
assert difference==24

# Independent bulk t^8 check by counting rooted simple polygons in Z^3.
origin=(0,0,0)
seen={origin}
loops=Counter()
def walk(x,n):
    if sum(map(abs,x))>8-n: return
    for i in range(3):
        for d in [-1,1]:
            nxt=x[:i]+(x[i]+d,)+x[i+1:]
            if nxt==origin and n>=3: loops[n+1]+=1
            if nxt not in seen and n<7:
                seen.add(nxt)
                walk(nxt,n+1)
                seen.remove(nxt)
walk(origin,0)
from fractions import Fraction as Q
simple={i:Q(loops[i],2*i) for i in (4,6,8)}
# log of even-graph sum cancels disjoint pairs of squares.
# Two distinct faces sharing an edge cannot occur together and give -1.
# Coincident pairs contribute -1/2 per face.
phi={2:0,4:simple[4],6:simple[6],8:simple[8]-3*comb(4,2)-Q(3,2)}
u_bulk={1:Q(1)}
for k in (3,5,7):
    u_bulk[k]=((k+1)*phi[k+1]-(k-1)*phi[k-1])/3
zero=-sum(u_bulk[k]*u_bulk[8-k] for k in u_bulk)
print("bulk simple polygons per site",simple)
print("bulk u odd coefficients 1..7",list(u_bulk.values()))
print("bulk [t^8] c0",zero,"implied weighted sum of c1..c9",zero-24)

