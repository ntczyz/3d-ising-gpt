"""Exact signed, checked 112-bit balanced limbs for a short transfer.
Every lane lies in [-2^27,2^27). In one convolution column there are
at most 4 products of such lanes, so |temporary| < 2^57. A non-zero
discarded digit (or carry) raises an exception. No modular reconstruction.
"""
import numba as nb
import numpy as np
from Fast188 import dot
N=4
BITS=28
B=1<<BITS
HALF=B//2

def pack(x):
    assert x.dtype==np.int64 and x.min()>=-(1<<60) and x.max()<=(1<<60)
    z=np.empty((*x.shape,N),dtype=np.int32)
    u=x.copy()
    for i in range(N):
        hi=(u+HALF)>>BITS
        z[...,i]=u-hi*B
        u=hi
    if u.any():raise OverflowError('pack')
    return z

def unpack_one(v):
    return sum(int(a)<<(j*BITS) for j,a in enumerate(v))

@nb.njit(inline="always")
def add(y,x,s):
    carry=np.int64(0)
    for j in range(N):
        z=np.int64(y[j])+s*np.int64(x[j])+carry
        carry=(z+HALF)>>BITS
        y[j]=z-carry*B
    if carry!=0:raise OverflowError("gate width")

@nb.njit(inline="always")
def sub_product(y,x,c):
    # Fast zero test. The arithmetic is performed only in signed int64.
    if (x[0]|x[1]|x[2]|x[3])==0:return
    carry=np.int64(0)
    for j in range(2*N-1):
        z=carry
        if j<N:z+=np.int64(y[j])
        for l in range(max(0,j-N+1),min(j+1,N)):
            z-=np.int64(x[l])*np.int64(c[j-l])
        carry=(z+HALF)>>BITS
        rem=z-carry*B
        if j<N:y[j]=rem
        elif rem!=0:raise OverflowError("product width")
    if carry!=0:raise OverflowError("product carry")

@nb.njit
def layer(x,edges):
    a=x.copy()
    for e in edges:
        for k in range(x.shape[0]-1,0,-1):
            for i in range(x.shape[1]):
                add(a[k,i],a[k-1,i^e],1)
    return a

@nb.njit
def step(x,edges,pop,w,alpha):
    a=layer(x,edges)
    y=np.zeros_like(x)
    for i in range(1,len(pop)):
        shift=pop[i]-2
        for k in range(x.shape[0]-shift):
            for j in range(N):
                y[k+shift,i,j]=a[k,i,j]
    for k in range(x.shape[0]):
        for j in range(k+1):
            if (a[j,0,0]|a[j,0,1]|a[j,0,2]|a[j,0,3])!=0:
                for i in range(x.shape[1]):sub_product(y[k,i],w[k-j,i],a[j,0])
        for j in range(1,k+1):
            if (alpha[j,0]|alpha[j,1]|alpha[j,2]|alpha[j,3])!=0:
                for i in range(x.shape[1]):sub_product(y[k,i],y[k-j,i],alpha[j])
    return y

@nb.njit
def difference(x,y):
    for k in range(x.shape[0]):
        for i in range(x.shape[1]):
            add(x[k,i],y[k,i],-1)
    return x

def wide_dot(left,x,e=0):
    sums=[0]*len(x)
    for i in range(N):
        row=dot(left,x[:,:,i],e)
        for j,z in enumerate(row):sums[j]+=z<<(BITS*i)
    return sums

def test():
    import random
    rng=random.Random(188)
    for _ in range(2500):
        a,b,c=[rng.randrange(-(1<<r),1<<r) for r in (59,54,54)]
        x=pack(np.array([a,b,c],dtype=np.int64))
        sub_product(x[0],x[1],x[2])
        assert unpack_one(x[0])==a-b*c
    z=pack(np.array([0,1<<59,1<<59],dtype=np.int64))
    try:sub_product(z[0],z[1],z[2])
    except OverflowError:return
    raise AssertionError("failed to trap overflow")

if __name__=='__main__':
    test()
    print("2500 exact multiply-subtract tests and overflow guard passed")
