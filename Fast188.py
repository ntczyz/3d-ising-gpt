"""Round 188 extra held-out diagonal. Recompute from edges, including r=6.
Compiled integer additions are checked against a conservative bound. Scalar
polynomials and inner products use Python integers. No bulk data or recurrence input.
"""
from collections import Counter
from pathlib import Path
from math import comb
from hashlib import sha256
from time import perf_counter
import numpy as np
import numba as nb
import json
CAP=1<<60
@nb.njit
def layer(w,edges):
    a=w.copy()
    for edge in edges:
        for k in range(a.shape[0]-1,0,-1):
            for i in range(a.shape[1]):
                # Each input has absolute value <= 2^60.
                x=a[k,i]+a[k-1,i^edge]
                if x < -CAP or x>CAP:
                    raise OverflowError("gate")
                a[k,i]=x
    return a

@nb.njit
def up(v,pop):
    z=np.zeros_like(v)
    for i in range(1,len(pop)):
        shift=pop[i]-2
        for k in range(v.shape[0]-shift):
            z[k+shift,i]=v[k,i]
    return z

@nb.njit
def axpy(y,c,x):
    if c==0:return
    if c < -CAP or c>CAP:raise OverflowError("coefficient")
    limit=CAP//abs(c)
    for q in range(len(x)):
        if x[q]>limit or x[q] < -limit:raise OverflowError("multiply")
        z=y[q]+c*x[q]
        if z < -CAP or z>CAP:raise OverflowError("accumulate")
        y[q]=z

@nb.njit
def minus(v,w,c):
    for k in range(v.shape[0]):
        for j in range(k+1):
            axpy(v[k],-c[j],w[k-j])
    return v

@nb.njit
def divide(v,alpha):
    assert alpha[0]==1
    for k in range(v.shape[0]):
        for j in range(1,k+1):
            axpy(v[k],-alpha[j],v[k-j])
    return v

def dot(left,v,e=0):
    s=[0]*len(v)
    for i,row in enumerate(v):
        nz=np.flatnonzero(row)
        if not len(nz):continue
        r=row[nz].astype(object)
        cols=nz^e
        for k in range(len(v)-i):
            a=int(left[k,cols].astype(object) @ r)
            s[i+k]+=a
    return s

def mul(a,b):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(len(a))]

def div(v,a):
    assert a[0]==1
    y=v.copy()
    for k in range(len(v)):
        y[k]-=sum(a[j]*y[k-j] for j in range(1,k+1))
    return y

def from_graph(m,edges,roots,order,last,include_zero=False):
    cols=1<<(m-1)
    pop=np.array([i.bit_count()+i.bit_count()%2 for i in range(cols)],dtype=np.int32)
    e=np.array([k>>1 for k in edges],dtype=np.int64)
    v=np.zeros((order+1,cols),dtype=np.int64)
    v[0,0]=1
    for i in range(order//2+2):
        left=layer(v,e)
        alpha=left[:,0].copy()
        w=divide(up(left,pop),alpha)
        if np.array_equal(v[2:],w[:-2]):break
        v[2:]=w[:-2]
    else: raise AssertionError('fixed point')
    Z=dot(left,v)
    ZZ=mul(Z,Z)
    rows={}
    for key,edge in roots.items():
        E=edge>>1
        B=dot(left,v,E)
        h=minus(v[:,np.arange(cols)^E].copy(),v,v[:,E].copy())
        data=[]
        for n in range(last+1):
            if n:
                a=layer(h,e)
                h=divide(minus(up(a,pop),w,a[:,0].copy()),alpha)
                del a
            if n or include_zero:
                d=mul(Z,dot(left,h,E))
                f=mul(B,dot(left,h))
                s=div([p-q for p,q in zip(d,f)],ZZ)
                if s[0]!=1 or any(s[1::2]):raise ValueError((n,s))
                data.append(s[::2])
        rows[key]=data
    return rows

def rectangle(W,H,order,last):
    def e(i,j):return (1<<i)^(1<<j)
    edges=[e(i+W*j,i+W*j+d) for i in range(W) for j in range(H)
           for d,ok in [(1,i+1<W),(W,j+1<H)] if ok]
    mult=Counter((min(i,W-2-i),min(j,H-1-j)) for i in range(W-1) for j in range(H))
    roots={(i,j):e(i+W*j,i+W*j+1) for i,j in mult}
    rows=from_graph(W*H,edges,roots,order,last)
    total=[[sum(mult[k]*rows[k][n][r] for k in mult) for r in range(order//2+1)]
           for n in range(last)]
    return {'orbits':{f'{i},{j}':dict(multiplicity=m,M=rows[i,j]) for (i,j),m in mult.items()},'sum':total}

def compute(r=6,last=14):
    boxes={}
    start=perf_counter()
    for l in range(r+1):
        for i in range(l+1):
            W,H=i+2,1+l-i
            boxes[f'{W}x{H}']=rectangle(W,H,2*r,last)
            print(W,H,'seconds since start',round(perf_counter()-start,1),flush=True)
    v=[]
    for n in range(last):
        row=[]
        for j in range(r+1):
            row.append(sum((-1)**d*comb(3,d)*boxes[f'{i+2}x{1+j-d-i}']['sum'][n][j]
                           for d in range(4) for i in range(j-d+1)))
        v.append(row)
    return dict(description='A_r(n), n=1..14, r=0..6. No zero-distance input.',
       source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),M=v,boxes=boxes)

if __name__=='__main__':
    data=compute()
    dst=Path(__file__).with_suffix('.json')
    raw=(json.dumps(data,indent=1)+'\n').encode()
    if dst.exists() and dst.read_bytes()!=raw:raise ValueError('different data')
    dst.write_bytes(raw)
    print(sha256(raw).hexdigest())
    print('r=6', [a[-1] for a in data['M']])
