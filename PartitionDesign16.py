"""Separated wings. All subgraphs use the SAME public sites as the full triple."""
from collections import Counter
from fractions import Fraction
from math import log, log1p
import numpy as np
from RibbonTransfer import D,plus,minus,mask_list
from PartitionDesign12 import A,B
from PartitionDesign13 import bracket

U=(2,-1,-1)
V=(1,1,-2)
def make_layer(word,d):
    offsets=[tuple(-x for x in d),(0,0,0),d]
    def active(n,o):
        k,r=divmod(n,len(word))
        p=tuple(o[i]+k*word.count(i)+word[:r].count(i) for i in range(3))
        return {p} if n%2 else {p,plus(minus(p,D[word[r-1]]),D[word[r]])}
    def layer(n):
        h=[active(n,o) for o in offsets]
        s=[({plus(p,e) for p in active(n-1,o) for e in D} |
            {minus(p,e) for p in active(n+1,o) for e in D})-f for o,f in zip(offsets,h)]
        return h,s
    return layer
def check_geometry(word,d):
    f=make_layer(word,d)
    for n in range(len(word)):
        h,s=f(n); hh,ss=f(n+1)
        # Even the full closed neighborhoods of both outer hidden components
        # are disjoint, and there is no physical edge between them.
        l,r=h[0]|s[0],h[2]|s[2]
        L,R=hh[0]|ss[0],hh[2]|ss[2]
        assert not l&r
        assert not any(plus(p,e) in R for p in l for e in D)
        assert not any(plus(p,e) in L for p in r for e in D)
def make_matrix(word,d,ids,t):
    f=make_layer(word,d)
    def sites(n):
        h,s=f(n)
        shared=(s[0]&s[1])|(s[1]&s[2])
        return sorted(shared.union(*(h[i] for i in ids))),shared
    mat=np.eye(len(mask_list(len(sites(3)[0]))),dtype=object)
    den=1
    for n in range(3,len(word)+3):
        l,ls=sites(n);r,rs=sites(n+1)
        edges=[(i,j) for i,p in enumerate(l) for j,q in enumerate(r)
               if minus(q,p) in D and (p not in ls or q not in rs)]
        nr=len(r); idx=np.arange(1<<(len(l)+nr))
        tab=np.zeros(len(idx),dtype=object);tab[0]=1
        for i,j in edges:
            tab=t.denominator*tab+t.numerator*tab[idx ^ (1<<(i+nr)) ^ (1<<j)]
        den*=t.denominator**len(edges)
        mat=mat@tab.reshape((1<<len(l),1<<nr))[np.ix_(mask_list(len(l)),mask_list(nr))]
    # Removing wings may create identically zero transient states; restrict
    # to the class that communicates with the open parity vacuum.
    live=[i for i in range(len(mat)) if mat[0,i] and mat[i,0]]
    assert not any(mat[i,k] and mat[k,j] for i in live for j in live
                   for k in set(range(len(mat)))-set(live))
    return mat,den,live
def stats(d,t):
    q={}
    for ids in [(0,1,2),(0,1),(1,2),(1,)]:
        a,sa,ia=make_matrix(A,d,ids,t);b,sb,ib=make_matrix(B,d,ids,t)
        # Trim only AFTER composition so mixed-word transient reductions
        # cannot silently remove an intermediate state.
        def bounds(mat,scale):
            reach={0}
            for _ in range(len(mat)):
                reach|={j for i in list(reach) for j in range(len(mat)) if mat[i,j]}
            back={0}
            for _ in range(len(mat)):
                back|={j for i in list(back) for j in range(len(mat)) if mat[j,i]}
            take=sorted(reach&back)
            sm=mat[np.ix_(take,take)]; assert (sm>0).all()
            den=10**30
            v=np.ones(len(sm),dtype=object)
            for _ in range(3): v=sm@v
            rats=[divmod(den*x,scale*y) for x,y in zip(sm@v,v)]
            return (Fraction(min(x for x,r in rats),den),
                    Fraction(max(x+int(r!=0) for x,r in rats),den))
        q[ids]=[bounds(a@a@b@b,(sa*sb)**2),bounds(a@b@a@b,(sa*sb)**2)]
    return q
def report(d,ends):
    for w in (A,B,A+B,B+A): check_geometry(w,d)
    l,h=[stats(d,t) for t in ends]
    def proportion(factors):
        b=Fraction(1);u=Fraction(1)
        for ids,word,ex in factors:
            if ex==1: b*=l[ids][word][0];u*=h[ids][word][1]
            else: b/=h[ids][word][1];u/=l[ids][word][0]
        return log1p(float(b-1))/432,log1p(float(u-1))/432
    g=(0,1,2);core=(1,);left=(0,1);right=(1,2)
    diff=proportion([(g,0,1),(g,1,-1)])
    c0=[(g,0,1),(core,0,1),(left,0,-1),(right,0,-1)]
    c1=[(q,1,e) for q,_,e in c0]
    conn=proportion(c0); cn1=proportion(c1)
    cd=proportion(c0+[(q,w,-e) for q,w,e in c1])
    print(d,"AABB-ABAB",diff,"middle connected AABB",conn,"ABAB",cn1,
          "connected contribution to difference",cd)
    assert conn[0]>0 and cn1[0]>0
    return diff
if __name__=="__main__":
    K=Fraction(221654626,10**9); x=2*K;term=Fraction(1);q=term
    for i in range(1,27): term*=x/i;q+=term
    tail=term*x/27/(1-x/28)
    grid=10**17
    Q=(Fraction((q*grid).__floor__(),grid),Fraction(((q+tail)*grid).__ceil__(),grid))
    ends=[(q-1)/(q+1) for q in Q]
    assert report(U,ends)[1]<0
    assert report(V,ends)[0]>0
