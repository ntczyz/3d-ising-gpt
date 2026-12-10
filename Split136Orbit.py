"""Memory estimate and rectangle transfer for large low-span free boxes."""
from itertools import product
from fractions import Fraction
import numpy as np
from Reciprocal135_packed import logarithm,extract


def rectangle(L,M,A,B,collect=True):
    n=L*M;dim=1<<(n-1);shape=(2,)*(n-1)
    idx=np.arange(dim,dtype=np.int32)
    parity=idx.copy()
    for step in (1,2,4,8,16):
        parity^=parity>>step
    full=idx|((parity&1)<<(n-1))
    pop=np.fromiter((int(u).bit_count()//2 for u in full),dtype=np.int8,count=dim)
    permutations=[tuple((M-1-y if fy else y)*L+(L-1-x if fx else x) for y in range(M) for x in range(L))
                  for fx,fy in product((0,1),repeat=2)]
    canonical=idx.copy()
    for p in permutations:
        transformed=np.zeros_like(idx)
        for i,j in enumerate(p):
            if j<n-1: transformed|=((full>>i)&1)<<j
        np.minimum(canonical,transformed,out=canonical)
    keep=canonical==idx
    edge_groups={};flips=[]
    for y,x in product(range(M),range(L)):
        s=y*L+x
        for ok,t,da,db in [(x+1<L,s+1,1,0),(y+1<M,s+L,0,1)]:
            if not ok: continue
            group=tuple(sorted(set(((1<<p[s])^(1<<p[t]))&(dim-1) for p in permutations)))
            edge_groups[group]=(da,db)
            mask=((1<<s)^(1<<t))&(dim-1)
            flips.append((tuple(n-2-i for i in range(n-1) if mask>>i&1),da,db))
    vac=np.zeros(shape,dtype=bool); vac.flat[0]=True
    reach={(0,0):vac}
    for d in range(1,A+B+1):
        for a in range(max(0,d-B),min(A,d)+1):
            b=d-a
            arr=np.zeros(shape,dtype=bool)
            for axes,da,db in flips:
                if a>=da and b>=db:
                    np.logical_or(arr,np.flip(reach[a-da,b-db],axis=axes),out=arr)
            reach[a,b]=arr
    states={k:np.flatnonzero(v.ravel()&reach[A-k[0],B-k[1]].ravel()&keep).astype(np.int32)
            for k,v in reach.items()}
    del reach,full,parity
    ordered=sorted(states,key=sum,reverse=True)
    lookup=np.empty(dim,dtype=np.int32);updates=[]
    map_bytes=0
    for group,(da,db) in edge_groups.items():
        subsets=[]
        for mask in range(1,1<<len(group)):
            size=mask.bit_count()
            if da*size>A or db*size>B: continue
            flip=0
            for i,m in enumerate(group):
                if mask>>i&1: flip^=m
            subsets.append((da*size,db*size,flip))
        work=[]
        for dst in ordered:
            previous=None
            for u,v,flip in subsets:
                src=dst[0]-u,dst[1]-v
                if src not in states or not len(states[dst]) or not len(states[src]): continue
                if src!=previous:
                    lookup.fill(-1);lookup[states[src]]=np.arange(len(states[src]),dtype=np.int32)
                    previous=src
                take=lookup[canonical[states[dst]^flip]]
                ix=np.nonzero(take>=0)[0].astype(np.int32)
                if not len(ix): continue
                if len(ix)==len(take):
                    map_bytes+=take.nbytes
                    if collect: work.append((src,dst,take,None))
                else:
                    map_bytes+=2*ix.nbytes
                    if collect: work.append((src,dst,take[ix],ix))
        updates.append(work)
    return states,updates,pop,map_bytes


def free_orbit(L,M,N,A,B,K):
    states,updates,pop,_=rectangle(L,M,2*A,2*B)
    e=(L-1)*M*N+(M-1)*L*N+(N-1)*L*M
    bits=(2*(A+B)*(4*e)**(2*(A+B+K))).bit_length()+2
    mask=(1<<(bits*(K+1)))-1
    shifts={key:np.asarray([int(v)*bits for v in pop[s]],dtype=object) for key,s in states.items()}
    arr={key:np.zeros(len(s),dtype=object) for key,s in states.items()}
    arr[0,0][0]=1
    for layer in range(N):
        for group in updates:
            for src,dst,take,ix in group:
                if ix is None: np.add(arr[src][take],arr[dst],out=arr[dst])
                else: arr[dst][ix]+=arr[src][take]
        if layer<N-1:
            for key,v in arr.items():
                np.left_shift(v,shifts[key],out=v)
                np.bitwise_and(v,mask,out=v)
    moments={(a,b):int(arr[a,b][0]) for a in range(0,2*A+1,2) for b in range(0,2*B+1,2)}
    return Fraction(extract(logarithm(moments,2*A,2*B,mask),K+1,bits)[K],2*(A+B))
