"""Secondary check: exact normalized moments of the free 4x3 infinite tube,
using forward transfer as in TestTransfer187.py. Nothing is fitted to c_0.
Numpy object arithmetic uses Python integers throughout.
"""
import numpy as np
from math import comb
import json
from Band188 import count,plane

def moments(W,H,x,y):
    N=48
    end=17
    masks=np.arange(1<<(W*H-1))
    masks=masks*2+np.array([int(k).bit_count()%2 for k in masks])
    pop=np.array([int(k).bit_count() for k in masks])
    def site(i,j): return 1<<(i+j*W)
    root=site(x,y)^site(x+1,y)
    edges=[site(i,j)^site(i+a,j+b) for j in range(H) for i in range(W)
           for a,b in ((0,1),(1,0)) if i+a<W and j+b<H]
    perm=[(masks^e)//2 for e in edges]
    chi=(masks^root)//2
    def D(v):
        w=v.copy()
        for p in perm:
            w[1:]+=w[:-1,p]
        return w
    def V(v):
        out=np.zeros_like(v)
        for k in range(0,W*H+1,2):
            out[k:,pop==k]=v[:N+1-k,pop==k]
        return out
    def div(a,s):
        assert s[0]==1
        w=a.copy()
        for j in range(1,N+1):
            for k in range(1,j+1):
                if s[k]:
                    w[j]-=s[k]*w[j-k]
        return w
    def dot(a,b):
        out=np.zeros(N+1,dtype=object)
        for j in range(N+1):
            out[j]=sum(a[k] @ b[j-k] for k in range(j+1))
        return out
    v=np.zeros((N+1,len(masks)),dtype=object)
    v[0,0]=1
    for step in range(N//2+2):
        nxt=V(D(v))
        alpha=nxt[:,0].copy()
        prev=v
        v=div(nxt,alpha)
    assert np.array_equal(v,prev)
    left=D(v)
    den=dot(left,v)
    u=div(dot(left,v[:,chi]),den)
    u2=np.convolve(u,u)[:N+1]
    f=v[:,chi]
    rows=[]
    for j in range(end+1):
        value=div(dot(left[:,chi],f),den)-u2
        assert not any(value[:2*j]) and value[2*j]==1
        rows.append(value)
        if j<end:
            f=div(V(D(f)),alpha)
    band=count(*plane(W,H))
    X,Y,Z=band["raw_coefficients"]
    checks=[]
    for start in range(3):
        r=5+start
        row=[rows[j][2*r+2*j] for j in range(start,start+2*r+2)]
        raw=sum((-1)**j*comb(2*r+1,j)*v for j,v in enumerate(row))
        actual=raw+(2*r+1)*band["leading"]
        prediction=X+(start+3)*Y+comb(start+3,2)*Z
        assert actual==prediction,(start,actual,prediction)
        checks.append(dict(n=start,row=row,difference=raw,corrected=actual,predicted=prediction))
    return checks

if __name__=="__main__":
    print(json.dumps(dict(tube4x3=moments(4,3,1,1)),indent=2))

