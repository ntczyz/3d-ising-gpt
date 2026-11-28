"""One scalar update per module after a fixed lookup on recent word history."""
from itertools import product
from fractions import Fraction as F
from math import log1p
import numpy as np
from PartitionDesign16 import U, make_layer, A, B, mask_list, minus, D
from Trial16Inverse import UNIT, layer, mul

def endpoints():
    x=2*F(221654626,10**9)
    term=total=F(1)
    for k in range(1,35):
        term*=x/k
        total+=term
    top=total+term*x/35/(1-x/36)
    grid=10**30
    for z in (F((total*grid).__floor__(),grid),F((top*grid).__ceil__(),grid)):
        yield (z-1)/(z+1)

def graph(word,n):
    get=make_layer(word,U)
    def sites(m):
        h,s=get(m)
        public=(s[0]&s[1])|(s[1]&s[2])
        return sorted(public.union(*h)),public
    a,s=sites(n)
    b,u=sites(n+1)
    return len(a),len(b),tuple((i,j) for i,x in enumerate(a) for j,y in enumerate(b)
                              if minus(y,x) in D and (x not in s or y not in u))

def small_graph(left,right,edges,t,upper):
    vertices=sorted(set(left+right)|{x for edge in edges for x in edge})
    bit={x:1<<k for k,x in enumerate(vertices)}
    ids=np.arange(1<<len(vertices))
    q=np.zeros(len(ids),dtype=object)
    q[0]=1
    for x,y in edges: q=t.denominator*q+t.numerator*q[ids^bit[x]^bit[y]]
    def masks(v):
        return [sum(bit[x] for i,x in enumerate(v) if m & (1<<i)) for m in mask_list(len(v))]
    den=t.denominator**len(edges)
    return np.array([[(q[i^j]*UNIT+(den-1 if upper else 0))//den for j in masks(right)]
                     for i in masks(left)],dtype=object)

def operator(word,t,upper):
    edges=[((n,i),(n+1,j)) for n in [1,2] for i,j in graph(word,n)[2]]
    cut=[(1,0),(3,2),(3,3),(3,4)]
    left=[(1,i) for i in range(5)]
    right=[(3,i) for i in range(5)]
    reach=set(left)-set(cut)
    while True:
        nxt=(reach|{a for a,b in edges if b in reach}|{b for a,b in edges if a in reach})-set(cut)
        if nxt==reach:break
        reach=nxt
    assert not reach & set(right)
    first=[e for e in edges if set(e)&reach]
    x=small_graph(left,cut,first,t,upper)
    y=small_graph(cut,right,[e for e in edges if e not in first],t,upper)
    m=y
    for n in range(3,13):
        m=mul(m,layer(*graph(word,n),t,upper),upper)
    return mul(m,x,upper)

def certify(depth,low,high):
    # v(h)=T_h e_vacuum normalized at its empty-source entry.
    histories=list(product(range(2),repeat=depth))
    vectors={}
    for hist in histories:
        v=np.array([1]+[0]*7,dtype=object)
        for i in reversed(hist): v=low[i]@v
        assert min(v)>0
        vectors[hist]=v
    worst=F(1)
    result={}
    for history,v in vectors.items():
        for i in range(2):
            new=(i,)+history[:-1]
            dst=vectors[new]
            rat=[]
            for ops in (low,high):
                rat.append([F(int(z*dst[0]),int(y*v[0]*UNIT))
                            for z,y in zip(ops[i]@v,dst)])
            a,b=min(rat[0]),max(rat[1])
            result[(i,)+history]=(a,b)
            worst=max(worst,b/a)
    return worst,result

if __name__=='__main__':
    lo,hi=endpoints()
    low=[operator(w,lo,False) for w in (A,B)]
    high=[operator(w,hi,True) for w in (A,B)]
    for depth in range(1,6):
        maxratio,q=certify(depth,low,high)
        print(depth,'uniform bracket width / site',log1p(float(maxratio-1))/108)
        if depth==2:
            for key,(a,b) in q.items():
                print(''.join('AB'[i] for i in key),float(a),float(b))
def periodic(word,q,depth):
    a,b=F(1),F(1)
    for k in range(len(word)):
        key=tuple(word[(k+j)%len(word)] for j in range(depth+1))
        lo,hi=q[key]
        a*=lo
        b*=hi
    return a,b

if __name__=='__main__':
    for d,cap in ((1,F(3237,10**14)),(2,F(2708,10**24)),(3,F(4019,10**34))):
        ratio,q=certify(d,low,high)
        assert ratio-1 < 108*cap
    _,q=certify(2,low,high)
    a,b=periodic((0,0,1,1),q,2)
    c,d=periodic((0,1,0,1),q,2)
    print('AABB-ABAB interval',*(log1p(float(r-1))/432 for r in (a/d,b/c)))
    assert b<c
    pair={}
    for i,j in product(range(2),repeat=2):
        pair[i,j]=(min(q[i,j,k][0] for k in range(2)),
                   max(q[i,j,k][1] for k in range(2)))
    for key,(a,b) in pair.items():
        print('reduced',''.join('AB'[i] for i in key),float(a),float(b))
    eps=max(b/a-1 for a,b in pair.values())/108
    print('pair-only width upper bound',float(eps))
    assert eps<F(1831,10**20)
    a,b=periodic((0,0,1,1),pair,1)
    c,d=periodic((0,1,0,1),pair,1)
    print('reduced AABB-ABAB',*(log1p(float(r-1))/432 for r in (a/d,b/c)))
    assert b<c

    # Same counts (AA,AB,BA,BB)=(2,2,2,0), but different 3-letter motifs.
    _,q=certify(3,low,high)
    a,b=periodic((0,0,1,0,0,1),q,3)
    c,d=periodic((0,0,0,1,0,1),q,3)
    print('AABAAB-AAABAB same-pair-count gap',*(log1p(float(r-1))/648 for r in (a/d,b/c)))

    small=a/d-1
    large=b/c-1
    assert small/(1+small)/648 > F(84043842,10**30)
    assert large/648 < F(84043844,10**30)

