"""Rank witnesses over a prime field for the triangle of adjacent chains."""
from itertools import combinations
from collections import Counter
import numpy as np
from PartitionDesign12 import A,B,D,plus,minus,mask_list
from fractions import Fraction
OFF=[(0,0,0),(2,-1,-1),(1,1,-2)]

def geo(n,w):
    def hidden(h,o):
        k,r=divmod(h,len(w))
        p=tuple(o[i]+k*w.count(i)+w[:r].count(i) for i in range(3))
        return {p} if h%2 else {p,plus(minus(p,D[w[(r-1)%len(w)]]),D[w[r]])}
    adj=[]
    for o in OFF:
        l={plus(p,d) for p in hidden(n-1,o) for d in D}
        r={minus(p,d) for p in hidden(n+1,o) for d in D}
        adj.extend((l|r)-hidden(n,o))
    freq=Counter(adj)
    shared={p for p,k in freq.items() if k>=2}
    return sorted(shared|set.union(*(hidden(n,o) for o in OFF))),shared

def slice_edges(n,w):
    l,s=geo(n,w);r,t=geo(n+1,w)
    return len(l),len(r),[(i,j) for i,x in enumerate(l) for j,y in enumerate(r)
                          if minus(y,x) in D and (x not in s or y not in t)]

prime=1009
def layer(n,w):
    l,r,es=slice_edges(n,w)
    m=len(es);pop=mask_list(l);out=mask_list(r)
    p=np.zeros(1<<(l+r),np.int64);p[0]=1
    ids=np.arange(len(p))
    for i,j in es:
        p=(41*p+9*p[ids ^ (1<<i) ^ (1<<(l+j))])%prime
    return p.reshape((1<<r,1<<l))[np.ix_(out,pop)].T

def pivots(a):
    a=a.copy();inds=list(range(len(a)));rows=[];cols=[]
    for c in range(a.shape[1]):
        i=len(rows); pos=np.flatnonzero(a[i:,c])
        if not len(pos):continue
        k=i+pos[0]
        inds[i],inds[k]=inds[k],inds[i];a[[i,k]]=a[[k,i]]
        rows.append(inds[i]);cols.append(c)
        a[i]=a[i]*pow(int(a[i,c]),-1,prime)%prime
        a[i+1:]=(a[i+1:]-a[i+1:,c,None]*a[i])%prime
    return rows,cols

def product(word,start,stop):
    m=layer(start,word)
    for n in range(start+1,stop):m=m@layer(n,word)%prime
    return m
if __name__=="__main__":
    for w in [A,B]:
        print("widths",[slice_edges(n,w)[0] for n in range(12)])
        L=layer(0,w)
        for n in range(12):
            if n:L=L@layer(n,w)%prime
            print(n+1,len(pivots(L)[0]),end=";")
        print()
    a=product(A,0,12);b=product(B,0,12)
    print("union rank",len(pivots(np.column_stack([a,b]))[0]))
    rows,cols=pivots(a)
    print("A pivots",rows,cols)
    from sympy import Matrix
    H=Matrix(a[np.ix_(rows,cols)].tolist())
    print("minor determinant",int(H.det())%prime)
    for w,expected in [(A,(374,314)),(B,(232,865))]:
        m=product(w,1,13)
        power=np.eye(16,dtype=np.int64);seq=[]
        for _ in range(31):
            seq.append(power.trace()%prime);power=power@m%prime
        H=Matrix([seq[i:i+16] for i in range(16)])
        got=int(Matrix(m.tolist()).det())%prime,int(H.det())%prime
        assert got==expected
        print("narrow transfer and trace-Hankel determinants",got)
