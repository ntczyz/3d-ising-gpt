"""Certify a cross-shaped four-spin log-Perron coefficient on the 3 by 3 tube."""
from fractions import Fraction as Q
from math import prod
import numpy as np
from mpmath import iv

iv.dps=50
K=iv.mpf('0.221654626')
qs=iv.exp(-2*K)
den=10**13
num=int(float(qs.a)*den)
assert iv.mpf(num)/den < qs and qs < iv.mpf(num+1)/den
lo,hi=Q(num,den),Q(num+1,den)
m=Q(1,100)
assert lo**9>m
states=range(512)
edges=[(i,j) for i in range(9) for j in range(i)
       if abs(i//3-j//3)+abs(i%3-j%3)==1]
def cut(s): return sum(((s>>i)^(s>>j))&1 for i,j in edges)
ks=np.array([[cut(s)+(s^r).bit_count() for r in states] for s in states],dtype=np.uint8)
mat=float(lo)**ks
u=np.ones(512)
for _ in range(60):
    u=mat@u
    u/=u.max()
w=[round(float(v)*10**14) for v in u]
assert min(w)>0
def collatz(q, f):
    d=q.denominator**21
    basis=[q.numerator**k*q.denominator**(21-k) for k in range(22)]
    bins=np.zeros((512,22),dtype=np.int64)
    for i in states:
        np.add.at(bins[i],ks[i],w)
    assert sum(w)<2**63
    return f(Q(sum(int(c)*x for c,x in zip(row,basis)),d*u) for row,u in zip(bins,w))
a=collatz(lo,min); b=collatz(hi,max)
delta=(b-a)/(a-b*(1-m))
assert 0<delta<Q(1,10**6)
A=(1<<1)|(1<<3)|(1<<5)|(1<<7)
pos=prod(w[s] for s in states if (s&A).bit_count()%2==0)
neg=prod(w[s] for s in states if (s&A).bit_count()%2==1)
coef=iv.log(iv.mpf(pos)/neg)/512
err=-iv.log(1-iv.mpf(delta.numerator)/delta.denominator)/2
bound=coef+iv.mpf([-err.b,err.b])
print('log Perron cross coefficient:',bound)
print('projective discrepancy upper bound:',float(delta))
assert bound.b<0
# Complete coefficient recursion on all 512 Walsh sectors up to degree 8.
# Vertical propagation shifts degree by the cardinality of its source,
# while each horizontal bond multiplies by 1+t*chi_edge.
N=512
ar=np.arange(N)
parity=np.array([[(-1)**((s&r).bit_count()) for r in states] for s in states],dtype=object)
W=np.zeros((9,N),dtype=object); W[0,0]=1
for depth in range(1,10):
    B=W.copy()
    for i,j in edges:
        B[1:] = B[1:]+B[:-1,ar^((1<<i)|(1<<j))]
    W=np.zeros_like(B)
    for i in states:
        shift=i.bit_count()
        if shift<=8:
            W[shift:,i]=B[:9-shift,i]
    wv=W@parity
    # d_n = n [t^n] log W from W'=W(log W)'.
    ds=np.zeros_like(wv)
    for n in range(1,9):
        ds[n]=n*wv[n]-sum((ds[i]*wv[n-i] for i in range(1,n)),0)
    coeffs=[Q(sum(ds[n]*parity[A]),n*N) for n in range(1,9)]
    assert coeffs==[0,0,0,0,0,0,0,-2]
print('depths 1..9: full 512-state log-Walsh coefficients through degree 8 = [0,0,0,0,0,0,0,-2]')
