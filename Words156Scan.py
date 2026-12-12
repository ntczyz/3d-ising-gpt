"""Scan physical corner spectra, using the exact shell structure for floating calculations."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["MKL_NUM_THREADS"]="1"
import numpy as np
from itertools import product

def build(w,n,t,edges,mask):
    x=np.arange(2**w)
    s=(1-2*((x[:,None] >> np.arange(w))&1))
    V=np.prod((1+t*s[:,None,:]*s[None,:,:])/2,axis=2)
    D=np.prod(np.array([(1+t*s[:,i]*s[:,j]) for i,j in edges]),axis=0)
    K=C=np.ones((1,1))
    wire=np.ones((len(x),1))
    for m in range(n):
        K=np.kron(V,K)
        B=np.zeros_like(K)
        g=len(C)
        for k in x:
            a=slice(k*g,(k+1)*g)
            B[a,a]=D[k]*wire[k,:,None]*C*wire[k,None,:]
        C=K@B@K.T
        wire=((V*D[None,:])[:,:,None]*wire[None,:,:]).reshape(len(x),-1)
    def vals(c):
        d=np.sqrt(wire[c])
        return np.linalg.eigvalsh(C*np.outer(d,d))[::-1]
    return vals(0),vals(mask)

def graphs(w):
    path=[(i,i+1) for i in range(w-1)]
    star=[(0,i) for i in range(1,w)]
    odd=sum(2**i for i in range(w) if i%2)
    yield "path",path,odd
    if w>=4:
        yield "star",star,1
        if w%2==0: yield "cycle",path+[(0,w-1)],odd
    if w>=5:
        yield "complete",[(i,j) for i in range(0,w,2) for j in range(1,w,2)],odd

if __name__=="__main__":
    best=(1e20,None)
    for w in range(2,9):
        for n in range(1,9//w+1):
            for graph,edges,mask in graphs(w):
                for t in [.005,.02,.06,.1,.15,.2,.24,.3,.4,.5,.67,.8,.95]:
                    A,B=build(w,n,t,edges,mask)
                    diff=(A-B).cumsum()/A[0]
                    j=np.argmin(diff)
                    now=(diff[j],(w,n,graph,t,j+1,A[0]/B[0]))
                    if now[0]<best[0]: best=now
                    if diff[j]<-1e-10:
                        print("bad",now)
                        break
    print("best",best)

