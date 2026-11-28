"""Non-translational free glide quotient of the (111)-layer transfer."""
from fractions import Fraction as Q
from math import factorial,log
import numpy as np

def table(a,b,js,integer):
    return np.array([[a**sum((s>>i&1)==(t>>j&1) for i,j in js)
                      *b**sum((s>>i&1)!=(t>>j&1) for i,j in js)
                      for t in range(16)] for s in range(16)],
                    dtype=object if integer else float)
def tables(a,b,integer=False):
    self=[(i,i) for i in range(4)]
    up=[(i,(i+h)%4) for i in range(4) for h in (0,1)]
    glide=[(i,(h-i)%4) for i in range(4) for h in (1,2)]
    return tuple(table(a,b,js,integer) for js in (self,up,glide))

def act(v,S,U,G):
    v=v.reshape((16,)*4)
    result=np.empty_like(v)
    for t0 in range(16):
        x=(U.T @ (v*S[:,t0,None,None,None]).reshape(16,-1)).reshape(v.shape)
        for j in (1,2):
            sh=[1]*4;sh[j-1]=sh[j]=16
            x=np.moveaxis(x*S.T.reshape(sh),j,0)
            x=np.moveaxis((U.T @ x.reshape(16,-1)).reshape(v.shape),0,j)
        result[t0]=np.sum(x*S.T[None,None,:,:]*G[:,t0],axis=-1)
    return result.ravel()

def key(x,y):
    return (x+y)%4,(x if (x+y)%8<4 else y+2)%4
def independent_check():
    s=(3,7,1,9)
    v=np.zeros((16,)*4,dtype=object);v[s]=1
    kernel=act(v,*tables(2,1,True)).reshape((16,)*4)
    edges=[]
    for j in range(4):
        for r in range(4):
            x,y=r,j-r
            assert key(x,y)==(j,r)
            for dx,dy in ((0,0),(0,1),(1,0)):
                k,i=key(x+dx,y+dy)
                edges.append((j,r,k,i))
    for t in np.ndindex((16,)*4):
        assert kernel[t]==2**sum((s[j]>>r&1)==(t[k]>>i&1) for j,r,k,i in edges)
def certify(q):
    a,b=q.numerator,q.denominator
    v=np.ones(65536)
    ws=tables(float(q),1)
    for _ in range(45):
        v=act(v,*ws)
        v/=v.max()
    v=np.maximum(1,np.rint(v*10**17).astype(np.int64)).astype(object)
    av=act(v,*tables(a,b,True))
    den=(a*b)**24
    scale=10**9
    up=max((av*scale+den*v-1)//(den*v))
    lo=min((av*scale)//(den*v))
    assert min(v)>0 and np.all(av*scale<=up*den*v) and np.all(lo*den*v<=av*scale)
    return Q(lo,scale),Q(up,scale)

if __name__=="__main__":
    independent_check()
    x=2*Q("0.221654626")
    lq,uq=Q(155785402,10**8),Q(155785403,10**8)
    s=sum(x**j/factorial(j) for j in range(21))
    assert lq<s<s+x**21/factorial(21)/(1-x/22)<uq
    low,_=certify(lq)
    _,up=certify(uq)
    print("glide tube",low,up,log(low)/16,log(up)/16)
