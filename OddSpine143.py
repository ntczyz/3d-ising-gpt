"""First primitive longitudinal resonance on an induced trivalent caterpillar."""
from pathlib import Path
import json
import numpy as np
import sympy as sp


def spine(k):
    middle=[(i,0) for i in range(k-1)]
    vertices=[(-1,0)]+middle+[(k-1,0)]+[(i,1 if i%2==0 else -1) for i in range(k-1)]
    return vertices,[(i,j) for j in range(len(vertices)) for i in range(j)
                     if sum(abs(a-b) for a,b in zip(vertices[i],vertices[j]))==1]


def witness(k,p):
    verts,edges=spine(k)
    m=len(edges)
    assert len(verts)==2*k and m==2*k-1
    assert all(sum(i in e for e in edges)%2 for i in range(2*k))
    r=pow(int(sp.primitive_root(p)),(p-1)//k,p)
    assert int(sp.n_order(r,p))==k
    factor=np.zeros(k+1,dtype=np.int64)
    for j in range(1,k):
        w=pow(r,j,p)
        factor[j]=w*pow(1-w,-1,p)%p
    N=1<<m
    boundary=np.zeros(N,dtype=np.int32)
    degree=np.zeros(N,dtype=np.int8)
    for i,(a,b) in enumerate(edges):
        d=1<<i
        boundary[d:2*d]=boundary[:d]^((1<<a)|(1<<b))
        degree[d:2*d]=degree[:d]+1
    byte_pop=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
    defects=byte_pop[boundary.view(np.uint8).reshape(N,4)].sum(axis=1)//2
    assert np.count_nonzero(defects==k)==1 and defects[-1]==k
    # proper[A] stores sum_{B subset A, |B| below current grade} f_B
    proper=np.ones(N,dtype=np.int64)
    for h in range(1,m):
        level=np.zeros(N,dtype=np.int64)
        idx=(degree==h)
        level[idx]=proper[idx]*factor[defects[idx]]%p
        for i in range(m):
            d=1<<i
            block=level.reshape(-1,2*d)
            block[:,d:]+=block[:,:d]
        proper=(proper+level)%p
    value=int(proper[-1])
    expected=pow(-2,k-1,p)*pow(k,-2,p)%p
    assert value==expected and value
    return {'k':k,'vertices':len(verts),'bonds':m,'p':p,'root':r,'H_mod_p':value}


if __name__=='__main__':
    primes=[2521,7561]  # both are 1 modulo every integer from 2 to 10
    out=[[witness(k,p) for k in range(2,11)] for p in primes]
    path=Path(__file__).with_suffix('.json')
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(out)
