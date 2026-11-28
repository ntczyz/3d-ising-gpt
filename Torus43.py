"""Independent finite torus calibration with the actual Walsh transfer (floating point)."""
import numpy as np

def transform(x):
    a=x.copy();step=1
    while step<len(a):
        pairs=a.reshape(-1,2*step)
        l=pairs[:,:step].copy();r=pairs[:,step:].copy()
        pairs[:,:step]=l+r;pairs[:,step:]=l-r
        step*=2
    return a

def check(w):
    n=w*w;t=7/32
    v=np.arange(1<<n,dtype=np.int64)
    grade=np.array([int(x).bit_count() for x in v])
    d=np.ones(len(v))
    for i in range(n):
        r,c=divmod(i,w)
        for j in [((r+1)%w)*w+c,r*w+(c+1)%w]:
            parity=((v>>i)^(v>>j))&1
            d*=1+t*(1-2*parity)
    b=t**(grade/2)
    def maxgrade(sel):
        x=np.where(sel,1.,0.);x/=np.linalg.norm(x)
        for _ in range(250):
            y=sel*b*transform(d*transform(b*x))/len(v)
            root=np.linalg.norm(y)
            new=y/root
            if np.linalg.norm(new-x)<1e-12: break
            x=new
        else:raise RuntimeError('no convergence')
        return root,np.sum(grade*x*x)/n
    even=(grade%2)==0
    full,mean=maxgrade(even)
    parts=[maxgrade(grade==k)[0] for k in range(0,n+1,2)]
    print(w,full,mean,'ratio vacuum,pairs,best homogeneous',d.mean()/full,
          maxgrade(even & (grade<=2))[0]/full,max(parts)/full)
if __name__=='__main__':
    check(3);check(4)
