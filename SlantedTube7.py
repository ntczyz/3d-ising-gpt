"""Certified 16-site cylinder transfer at n=x+y with skew (u,z) periods."""
from fractions import Fraction as Q
from math import log
import numpy as np

def transverse():
    # Within each plane the only bonds are along physical z.
    return [(4*z+u,4*((z+1)%4)+(u if z<3 else (u-2)%4))
            for z in range(4) for u in range(4)]

def crossed(s,t):
    # s is the target row; t is the source row.
    return sum(((s>>((u+h)%4))^(t>>u))&1==0
               for u in range(4) for h in (0,1))

def act(v,B,weight):
    a=v.reshape(16,16,16,16)
    for k in range(4):
        a=np.moveaxis(a,k,0)
        shape=a.shape
        a=np.moveaxis((B @ a.reshape(16,-1)).reshape(shape),0,k)
    return weight*a.reshape(-1)

def certify(q):
    xs=np.arange(65536)
    m=sum(((((xs>>i)^(xs>>j))&1)==0).astype(np.int16) for i,j in transverse())
    c=np.array([[crossed(s,t) for t in range(16)] for s in range(16)])
    wf,Bf=float(q)**m,float(q)**c
    v=np.ones(65536)
    for _ in range(64):
        v=act(v,Bf,wf)
        v/=v.max()
    v=np.maximum(1,np.rint(v*10**17).astype(np.int64)).astype(object)
    a,b=q.numerator,q.denominator
    wt=np.array([a**i*b**(16-i) for i in range(17)],dtype=object)[m]
    bt=np.array([a**i*b**(8-i) for i in range(9)],dtype=object)[c]
    den=(a*b)**24
    av=act(v,bt,wt)
    scale=10**9
    up=max((av*scale+den*v-1)//(den*v))
    assert min(v)>0 and np.all(av*scale<=up*den*v)
    return Q(up,scale)

if __name__=="__main__":
    q=Q(155785403,100000000)
    bound=certify(q)
    print(q,bound,log(bound)/16)
