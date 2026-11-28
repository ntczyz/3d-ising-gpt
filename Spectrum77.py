"""Simultaneous cut-energy / spin-degree modes and actual free-end transfer moments."""
from collections import Counter

import numpy as np
import sympy as sp
from Memory76 import grid, orbits


def mode_search(rows, cols):
    os = orbits(rows,cols)
    index = {s:i for i,o in enumerate(os) for s in o}
    edges = [(1<<i)|(1<<j) for i,j in grid(rows,cols)]
    energy = sp.zeros(len(os))
    for i,o in enumerate(os):
        for e in edges:
            energy[i,index[o[0]^e]] += 1
    found=[]
    for k in range(0,rows*cols+1,2):
        inside=[i for i,o in enumerate(os) if o[0].bit_count()==k]
        outside=[i for i in range(len(os)) if i not in inside]
        ker=energy.extract(outside,inside).nullspace()
        if not ker: continue
        base=sp.Matrix.hstack(*ker)
        square=energy.extract(inside,inside)
        for cut in range(len(edges)+1):
            for x in ((square-(len(edges)-2*cut)*sp.eye(len(inside)))*base).nullspace():
                v=base*x
                found.append((k,cut,[(os[i][0],str(f)) for i,f in zip(inside,v) if f]))
    return found


def reduce_hankel(m, n, p):
    a=np.array([m[i:i+n] for i in range(n)],dtype=np.int64)
    r,det=0,1
    for j in range(n):
        hits=np.flatnonzero(a[r:,j])
        if not hits.size: continue
        i=r+int(hits[0])
        if i!=r:
            a[[i,r]]=a[[r,i]]
            det=-det
        z=int(a[r,j])
        det=det*z%p
        a[r+1:] = (a[r+1:] - ((a[r+1:,j:j+1]*pow(z,-1,p))%p)*a[r:r+1])%p
        r+=1
    return r,det%p if r==n else 0


def free_sequence(rows,cols,p=1009,os=None):
    if os is None: os=orbits(rows,cols)
    u=5*pow(23,-1,p)%p
    l=1<<(rows*cols)
    w=np.zeros(l,dtype=np.int64)
    w[0]=1
    idx=np.arange(l)
    for i,j in grid(rows,cols):
        w=(w+u*w[idx^((1<<i)|(1<<j))])%p
    rep=np.array([o[0] for o in os])
    transfer=np.stack([w[rep[:,None]^np.array(o)].sum(axis=1)*pow(u,o[0].bit_count(),p)%p
                       for o in os],axis=1)
    v=np.zeros(len(os),dtype=np.int64)
    v[0]=1
    seq=[]
    for _ in range(2*len(os)):
        seq.append(int(v[0]))
        v=transfer@v%p
    return seq


def free_moments(rows,cols,p=1009):
    os=orbits(rows,cols)
    seq=free_sequence(rows,cols,p,os)
    rank,_=reduce_hankel(seq,len(os),p)
    return len(os),rank,reduce_hankel(seq,rank,p)[1]


if __name__=="__main__":
    for h,w in ((2,2),(2,3),(2,4),(3,3),(3,4)):
        print((h,w),free_moments(h,w),flush=True)
        print("modes",mode_search(h,w),flush=True)
