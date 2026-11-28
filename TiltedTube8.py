"""(111) 4x4 cylinder transfer, exact upper certificate for its Perron root."""
from fractions import Fraction as Q
from math import log, factorial
import numpy as np
from SlantedTube7 import transverse, crossed, act as old_act

def tables(a,b,integer=False):
    def weight(s,t,k):
        n=4-(s^t).bit_count()
        if k==8:
            rr=((t<<3)&15)|(t>>1)
            n+=4-(s^rr).bit_count()
        return a**n*b**(k-n)
    return tuple(np.array([[weight(s,t,k) for t in range(16)] for s in range(16)],
                         dtype=object if integer else float) for k in (8,4))

def apply(v,A,B):
    result=np.empty((16,16,16,16),dtype=v.dtype)
    v=v.reshape(16,16,16,16)
    for t0 in range(16):
        x=(B.T @ (v*A[:,t0,None,None,None]).reshape(16,-1)).reshape(v.shape)
        for j in (1,2):
            sh=[1]*4;sh[j-1]=sh[j]=16
            x=np.moveaxis(x*A.T.reshape(sh),j,0)
            x=np.moveaxis((B.T @ x.reshape(16,-1)).reshape(v.shape),0,j)
        result[t0]=np.sum(x*A.T[None,None,:,:]*B[:,t0],axis=-1)
    return result.ravel()

def certify(q):
    a,b=q.numerator,q.denominator
    A,B=tables(float(q),1)
    v=np.ones(16**4)
    for _ in range(45):
        v=apply(v,A,B)
        v/=v.max()
    v=np.maximum(1,np.rint(v*10**17).astype(np.int64)).astype(object)
    A,B=tables(a,b,True)
    av=apply(v,A,B)
    den=(a*b)**24
    scale=10**9
    m=max((av*scale+den*v-1)//(den*v))
    floor=min((av*scale)//(den*v))
    assert min(v)>0 and np.all(av*scale<=m*den*v) and np.all(av*scale>=floor*den*v)
    return Q(floor,scale),Q(m,scale)

def independent_check():
    # A single occupied input configuration has a known transfer column,
    # evaluated directly from the 48 original cubic bonds for every output.
    s=(3,7,1,9)
    v=np.zeros((16,)*4,dtype=object)
    v[s]=1
    A,B=tables(2,1,True)
    result=apply(v,A,B).reshape((16,)*4)
    for t in np.ndindex((16,)*4):
        n=sum((s[j]>>i&1)==(t[l]>>k&1)
              for j in range(4) for i in range(4)
              for l,k in ((j,i),(j,(i+1)%4),((j+1)%4,i)))
        assert result[t]==2**n

def previous_lower(q):
    xs=np.arange(65536)
    m=sum(((((xs>>i)^(xs>>j))&1)==0).astype(np.int16) for i,j in transverse())
    c=np.array([[crossed(s,t) for t in range(16)] for s in range(16)])
    v=np.ones(65536)
    for _ in range(64):
        v=old_act(v,float(q)**c,float(q)**m)
        v/=v.max()
    v=np.maximum(1,np.rint(v*10**17).astype(np.int64)).astype(object)
    a,b=q.numerator,q.denominator
    wt=np.array([a**i*b**(16-i) for i in range(17)],dtype=object)[m]
    bt=np.array([a**i*b**(8-i) for i in range(9)],dtype=object)[c]
    av=old_act(v,bt,wt)
    return Q(min((av*10**9)//((a*b)**24*v)),10**9)

if __name__=="__main__":
    q=Q(155785403,100000000)
    x=2*Q("0.221654626")
    taylor=sum(x**j/factorial(j) for j in range(21))
    assert q-Q(1,10**8)<taylor<taylor+x**21/factorial(21)/(1-x/22)<q
    independent_check()
    l,u=certify(q)
    old=previous_lower(q-Q(1,10**8))
    assert old>u
    print(q,l,u,log(l)/16,log(u)/16,"previous tube lower",old)
