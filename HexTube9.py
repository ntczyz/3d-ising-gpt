"""Nineteen-site hexagonal tube, exact Collatz check after orbit compression.

The largest allocation is an orbit matrix of about 165 MiB. Four worker
threads are used at most. No full 2^19 by 2^19 matrix is constructed.
"""
from fractions import Fraction as Q
from math import log
import numpy as np
from numba import njit, prange, set_num_threads
from numba.extending import intrinsic
from numba.core import types
from llvmlite import ir

N=19
mask=(1<<N)-1
def orbit_table():
    label=np.full(1<<N,-1,dtype=np.int32)
    reps=[]
    for x in range(1<<N):
        if label[x]!=-1:
            continue
        ys=set()
        for a in [1,7,11]:
            y=sum(((x>>i)&1)<<(a*i%19) for i in range(19))
            for j in range(19):
                r=((y<<j)|(y>>(19-j)))&mask
                ys.update((r,r^mask))
        orbit=list(ys)
        assert np.all(label[orbit]==-1)
        label[orbit]=len(reps)
        reps.append(x)
    return np.array(reps,dtype=np.int32),label

@intrinsic
def pop(typingctx,x):
    if x!=types.int32:
        return None
    def codegen(context,builder,signature,args):
        f=builder.module.declare_intrinsic("llvm.ctpop",[ir.IntType(32)])
        return builder.call(f,args)
    return types.int32(x),codegen

@njit
def sites(t):
    a=t
    b=(t>>1)|((t&1)<<18)
    d=(t>>12)|((t&4095)<<7)
    u=np.int32(mask ^ ((a^b)|(a^d)))
    m=np.int32((a&b)|(a&d)|(b&d))
    return u,m,19-pop(u)

@njit(parallel=True)
def matrix(reps,label,powers):
    result=np.zeros((len(reps),len(reps)))
    for i in prange(len(reps)):
        u,m,base=sites(reps[i])
        for s in range(1<<19):
            diff=np.int32(s^m)
            k=base+pop(diff)+2*pop(np.int32(diff&u))
            result[i,label[s]]+=powers[k]
    return result

@njit(parallel=True)
def counts(reps,full):
    result=np.zeros((len(reps),58),dtype=np.int64)
    for i in prange(len(reps)):
        u,m,base=sites(reps[i])
        for s in range(1<<19):
            diff=np.int32(s^m)
            k=base+pop(diff)+2*pop(np.int32(diff&u))
            result[i,k]+=full[s]
    return result

def certify():
    set_num_threads(4)
    reps,label=orbit_table()
    print("orbits",len(reps),flush=True)
    q=Q(155785403,100000000)
    U=matrix(reps,label,np.array([float(q)**(-k) for k in range(58)]))
    v=np.ones(len(reps))
    for _ in range(55):
        v=U@v
        v/=v.max()
    del U
    v=np.maximum(1,np.rint(v*10**12).astype(np.int64))
    assert int(v.max())*(1<<19)<2**63
    bins=counts(reps,v[label])
    # Independent direct calculation: three separate disagreement masks,
    # no majority identity, float-free, includes a nonrepresentative row.
    states=np.arange(1<<19,dtype=np.int32)
    pc=np.array([s.bit_count() for s in range(1<<19)],dtype=np.uint8)
    for t in (0,74761,mask^74761,0x6BAA5):
        dif=pc[states^t].copy()
        for d in (1,12):
            r=((t>>d)|(t<<(19-d)))&mask
            dif+=pc[states^r]
        row=np.zeros(58,dtype=np.int64)
        np.add.at(row,dif,v[label])
        assert (row==bins[label[t]]).all()
    a,b=q.numerator,q.denominator
    weights=[a**(57-k)*b**k for k in range(58)]
    numer=[sum(int(h)*w for h,w in zip(row,weights)) for row in bins]
    sumq=int(v[label].sum())
    assert all(int(row.sum())==sumq for row in bins)
    scale=10**6
    # Odd bond count: square the positive ratios to eliminate sqrt(ab)^57.
    den=(a*b)**57
    hi=max((n*n*scale+den*int(z)**2-1)//(den*int(z)**2) for n,z in zip(numer,v))
    lo=min((n*n*scale)//(den*int(z)**2) for n,z in zip(numer,v))
    assert all(n*n*scale<=hi*den*int(z)**2 for n,z in zip(numer,v))
    assert all(n*n*scale>=lo*den*int(z)**2 for n,z in zip(numer,v))
    print("squared-root bracket",Q(lo,scale),Q(hi,scale),"pressure",log(Q(hi,scale))/38,flush=True)

if __name__=="__main__":
    certify()
