"""Finite two-layer transfer on exact replica-swap and strip-reflection orbits."""
from itertools import product
from time import monotonic
import numpy as np
from Reciprocal135_packed import logarithm


def geometry(height,B):
    n=2*height
    dim=1<<(n-1)
    ids=np.arange(dim,dtype=np.int32)
    parity=ids.copy()
    for step in (1,2,4,8,16):
        parity ^= parity>>step
    full=ids|((parity&1)<<(n-1))
    pop=np.fromiter((int(t).bit_count()//2 for t in full),dtype=np.int8,count=dim)
    permutations=[tuple(2*(height-1-y if flip else y)+(1-x if swap else x)
                        for y in range(height) for x in range(2))
                  for flip,swap in product((False,True),repeat=2)]
    canon=ids.copy()
    for perm in permutations[1:]:
        p=np.zeros_like(ids)
        for i,j in enumerate(perm):
            if j<n-1:
                p|=((full>>i)&1)<<j
        np.minimum(canon,p,out=canon)
    edges=[]
    for y in range(height):
        edges.append((2*y,2*y+1,1,0))
        if y+1<height:
            for x in (0,1):
                edges.append((2*y+x,2*(y+1)+x,0,1))
    groups={}
    shape=(2,)*(n-1)
    flips=[]
    for u,v,a,b in edges:
        orbit=tuple(sorted(set(((1<<p[u])^(1<<p[v]))&(dim-1) for p in permutations)))
        groups[orbit]=(a,b)
        m=((1<<u)^(1<<v))&(dim-1)
        axes=tuple(n-2-i for i in range(n-1) if m>>i&1)
        flips.append((a,b,axes))
    vac=np.zeros(shape,dtype=bool); vac.flat[0]=True
    reach={(0,0):vac}
    for d in range(1,2+B+1):
        for a in range(max(0,d-B),min(d,2)+1):
            b=d-a
            arr=np.zeros(shape,dtype=bool)
            for da,db,axes in flips:
                if a>=da and b>=db:
                    np.logical_or(arr,np.flip(reach[a-da,b-db],axis=axes),out=arr)
            reach[a,b]=arr
    reps=canon==ids
    states={k:np.flatnonzero(v.ravel()&reach[2-k[0],B-k[1]].ravel()&reps).astype(np.int32)
            for k,v in reach.items()}
    del reach,full,parity
    ordered=sorted(states,key=sum,reverse=True)
    lookup=np.empty(dim,dtype=np.int32)
    updates=[]
    for orbit,(da,db) in groups.items():
        subsets=[]
        for mask in range(1,1<<len(orbit)):
            weight=mask.bit_count()
            if da*weight>2 or db*weight>B: continue
            flip=0
            for i,m in enumerate(orbit):
                if mask>>i&1: flip^=m
            subsets.append((da*weight,db*weight,flip))
        group=[]
        for dst in ordered:
            a,b=dst
            if not len(states[dst]): continue
            previous=None
            for da0,db0,flip in subsets:
                src=a-da0,b-db0
                if src not in states or not len(states[src]): continue
                if src!=previous:
                    lookup.fill(-1)
                    lookup[states[src]]=np.arange(len(states[src]),dtype=np.int32)
                    previous=src
                gather=lookup[canon[states[dst]^flip]]
                ix=np.nonzero(gather>=0)[0].astype(np.int32)
                if ix.size:
                    if len(ix)==len(gather):
                        group.append((src,dst,gather,None))
                    else:
                        group.append((src,dst,gather[ix],ix))
        updates.append(group)
    return states,updates,pop


def box(height,k,count,bits):
    t=monotonic()
    states,updates,pop=geometry(height,2*k)
    mask=(1<<(count*bits))-1
    arr={key:np.zeros(len(s),dtype=object) for key,s in states.items()}
    shifts={key:np.asarray([int(v)*bits for v in pop[s]],dtype=object) for key,s in states.items()}
    arr[0,0][0]=1
    delta=0
    for depth in range(1,count+1):
        for group in updates:
            for src,dst,gather,ix in group:
                if ix is None:
                    np.add(arr[dst],arr[src][gather],out=arr[dst])
                else:
                    arr[dst][ix]+=arr[src][gather]
        if depth>=count-1:
            mom={(a,b):int(arr[a,b][0]) for a in (0,2) for b in range(0,2*k+1,2)}
            delta+=(1 if depth==count else -1)*logarithm(mom,2,2*k,mask)
        if depth<count:
            for key,v in arr.items():
                np.left_shift(v,shifts[key],out=v)
                np.bitwise_and(v,mask,out=v)
        if depth in (1,5,10,20,30,count):
            print("orbit section",height,"layer",depth,"/",count,f"{monotonic()-t:.1f}s",flush=True)
    return delta&mask
