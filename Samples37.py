"""Specialized column moments for all sixth-order families, using exact modular integer arithmetic."""
from Column37 import join
from Jet37 import families
import numpy as np
from numba import njit
from multiprocessing import Pool
import time

@njit(cache=True)
def calc(ptr,jj,weights,h,term,marker,prime,n):
    v=term.copy()
    other=np.empty_like(v)
    out=np.empty(n+1,dtype=np.int64)
    mul=weights.copy()
    for e in range(len(jj)):
        if h[e]==1:mul[e]*=marker
        if h[e]==2:mul[e]*=marker*marker
    for w in range(n+1):
        out[w]=v[0]
        if w==n: break
        for i in range(len(v)):
            val=np.int64(0)
            for e in range(ptr[i],ptr[i+1]):val+=mul[e]*v[jj[e]]
            other[i]=val%prime
        v,other=other,v
    return out

def arrays(T,end):
    ptr=np.zeros(len(T)+1,dtype=np.int32); js=[]; hs=[]; vs=[]
    for i,row in enumerate(T):
        for h,j,v in row:
            hs.append(h);js.append(j);vs.append(v)
        ptr[i+1]=len(js)
    term=np.array([int(i in end) for i in range(len(T))],dtype=np.int64)
    return ptr,np.asarray(js,dtype=np.int32),np.asarray(vs,dtype=np.int64),np.asarray(hs,dtype=np.int8),term

def one(item):
    c,d,a,b=item
    T,end,_=join(a,b)
    args=arrays(T,end)
    M=max(sum(abs(v) for h,j,v in row) for row in T)
    p=1000000007
    assert M*25*(p-1)<2**63
    samples=[(calc(*args,y,p,82)*((c*pow(y,-d,p))%p))%p for y in (1,2,3,5)]
    return len(T),len(args[1]),samples

if __name__=='__main__':
    import json,sys
    from pathlib import Path
    p=1000000007; s=np.zeros((4,83),dtype=np.int64)
    states=edges=0; t=time.perf_counter(); fs=families()
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as pool:
        for i,(n,m,row) in enumerate(pool.imap_unordered(one,fs,chunksize=3),1):
            states+=n;edges+=m; s=(s+row)%p
            if i%200==0: print(i,len(fs),states,edges,round(time.perf_counter()-t,1),flush=True)
    print('done',states,edges,round(time.perf_counter()-t,2))
    Path('Samples37.json').write_text(json.dumps(dict(prime=p,markers=[1,2,3,5],samples=s.tolist(),states=states,edges=edges)),encoding='utf8')
