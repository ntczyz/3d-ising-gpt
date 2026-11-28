"""Exact source-marker polynomials through width 33. No floating-point arithmetic.
Four base-2^32 limbs per coefficient. Each family's absolute terminal-path count is
checked independently before decoding a signed coefficient out of the residue ring.
"""
from functools import partial
from multiprocessing import Pool
from pathlib import Path
import json,time
import numpy as np
from numba import njit
from Column37 import join
from Jet37 import families

@njit(cache=True)
def exact(ptr,jj,cc,dh,finish,n,limbs):
    old=np.zeros((len(finish),limbs,n+2),np.int64)
    new=np.zeros_like(old)
    absold=np.zeros((len(finish),limbs),np.int64)
    absnew=np.zeros_like(absold)
    result=np.zeros((n+1,limbs,n+2),np.int64)
    bound=np.zeros((n+1,limbs),np.int64)
    mask=np.int64(2**32-1)
    for i in range(len(finish)):
        old[i,0,0]=finish[i]
        absold[i,0]=finish[i]
    for w in range(n+1):
        result[w]=old[0];bound[w]=absold[0]
        if w==n:break
        for i in range(len(finish)):
            for l in range(limbs):
                for k in range(w+2):new[i,l,k]=0
                absnew[i,l]=0
            for e in range(ptr[i],ptr[i+1]):
                j=jj[e];c=cc[e];s=dh[e]
                for l in range(limbs):
                    absnew[i,l]+=abs(c)*absold[j,l]
                    for k in range(w+1):new[i,l,k+s]+=c*old[j,l,k]
            for l in range(limbs-1):
                absnew[i,l+1]+=absnew[i,l]>>32
                absnew[i,l]&=mask
                for k in range(w+2):
                    new[i,l+1,k]+=new[i,l,k]>>32
                    new[i,l,k]&=mask
            for k in range(w+2):new[i,limbs-1,k]&=mask
            # Untruncated positive majorant for every accepting suffix.
            assert absnew[i,limbs-1]<2**31
        old,new=new,old
        absold,absnew=absnew,absold
    return result,bound

def specialize(job,n=33):
    c,d,a,b=job; T,end,_=join(a,b)
    parity={0:0};todo=[0]
    for i in todo:
        for h,j,v in T[i]:
            p=(parity[i]+h)%2
            if j not in parity:parity[j]=p;todo.append(j)
            assert parity[j]==p
    assert all(parity[i]==0 for i in end)
    ptr=[0]; dst=[]; coeff=[]; grade=[]
    for i,row in enumerate(T):
        for h,j,v in row:
            dst.append(j);coeff.append(v);grade.append((parity[i]+h-parity[j])//2)
        ptr.append(len(dst))
    assert all(h in (0,1) for h in grade)
    M=max(sum(abs(v) for h,j,v in row) for row in T)
    assert (2**32-1)*(M+2)<2**63-1
    out,bounds=exact(np.int32(ptr),np.int32(dst),np.int64(coeff),np.int32(grade),
                     np.int64([int(i in end) for i in range(len(T))]),n,4)
    rows=[];peak=0
    for w in range(n+1):
        bound=sum(int(a)<<(32*i) for i,a in enumerate(bounds[w]))
        vals=[0]*(w+1)
        for k in range(w+1):
            z=sum(int(a)<<(32*i) for i,a in enumerate(out[w,:,k]))
            if z>=2**127:z-=2**128
            assert abs(z)<=bound
            if z:
                j=k-d//2
                assert 0<=j<=w
                vals[j]=c*z
        rows.append(vals);peak=max(peak,bound)
    return rows,len(T),len(dst),peak,M
if __name__=='__main__':
    import sys
    N=int(sys.argv[1]) if len(sys.argv)>1 else 33
    cutoff=int(sys.argv[3]) if len(sys.argv)>3 else None
    fs=families()[:cutoff];tic=time.perf_counter();S=E=P=M=0
    rows=[[0]*(w+1) for w in range(N+1)]
    with Pool(int(sys.argv[2]) if len(sys.argv)>2 else 6) as pool:
        for i,(block,st,ed,bound,weight) in enumerate(pool.imap_unordered(partial(specialize,n=N),fs,chunksize=2),1):
            for w,r in enumerate(block):
                for j,c in enumerate(r):rows[w][j]+=c
            S+=st;E+=ed;P=max(P,bound);M=max(M,weight)
            if i%100==0:print(i,len(fs),round(time.perf_counter()-tic,1),flush=True)
    print('done',S,E,P,M,round(time.perf_counter()-tic,2),flush=True)
    if cutoff is None:
        Path('ExactRows37.json').write_text(json.dumps(dict(rows=rows,states=S,edges=E,largest_terminal_bound=P,maxrow=M)),encoding='utf8')
