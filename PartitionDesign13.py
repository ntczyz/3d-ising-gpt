"""Exact positive transfer for a three-way ribbon. Length is measured in physical sites."""
from collections import Counter
from fractions import Fraction
from math import log,log1p
import numpy as np
from RibbonTransfer import D,plus,minus,mask_list
from PartitionDesign12 import A,B,matrix as pair_matrix

OFF=((0,0,0),(2,-1,-1),(1,1,-2))
def slices(word):
    def hidden(n,o):
        k,r=divmod(n,len(word))
        p=tuple(o[i]+k*word.count(i)+word[:r].count(i) for i in range(3))
        if n%2: return {p}
        return {p,plus(minus(p,D[word[r-1]]),D[word[r]])}
    def layer(n):
        freq=Counter()
        h=set()
        for o in OFF:
            sites=hidden(n,o)
            h |= sites
            out=({plus(p,d) for p in hidden(n-1,o) for d in D} |
                 {minus(p,d) for p in hidden(n+1,o) for d in D})-sites
            freq.update(out)
        shared={p for p,k in freq.items() if k>=2}
        return sorted(h|shared),shared,Counter(freq[p] for p in shared)
    return layer
def matrix(word,t):
    geo=slices(word)
    mat=np.eye(len(mask_list(len(geo(1)[0]))),dtype=object)
    scale=1
    for n in range(1,len(word)+1):
        left,ls,_=geo(n);right,rs,_=geo(n+1)
        edges=[(i,j) for i,p in enumerate(left) for j,q in enumerate(right)
               if minus(q,p) in D and (p not in ls or q not in rs)]
        nR=len(right)
        ids=np.arange(1<<(len(left)+nR))
        counts=np.zeros(len(ids),dtype=object);counts[0]=1
        for i,j in edges:
            counts=t.denominator*counts+t.numerator*counts[ids ^ (1<<(i+nR)) ^ (1<<j)]
        table=counts.reshape((1<<len(left),1<<nR))
        mat=mat@table[np.ix_(mask_list(len(left)),mask_list(nR))]
        scale*=t.denominator**len(edges)
    assert (mat>0).all()
    return mat,scale
def bracket(m,s,steps=3):
    v=np.ones(len(m),dtype=object)
    for _ in range(steps): v=m@v
    q=[Fraction(x,s*y) for x,y in zip(m@v,v)]
    return min(q),max(q)
def report(t):
    a,sa=matrix(A,t)
    b,sb=matrix(B,t)
    pa,ps=pair_matrix(A,t)
    tri=bracket(a,sa);pair=bracket(pa,ps)
    # Equal-density comparison over 216 physical sites: two triangle packs vs
    # three two-chain packs over one common module.
    gain=tri[0]**2/pair[1]**3
    print("t =",t, "triangle A packed",log(float(tri[0]))/108,
          "pair A packed",log(float(pair[1]))/72,
          "triangle-minus-pair lower",log(float(gain))/216)
    assert gain>1
    u=a@a@b@b;v=a@b@a@b
    us=(sa*sb)**2
    ul,uh=bracket(u,us);vl,vh=bracket(v,us)
    lo,hi=ul/vh,uh/vl
    print("triangle AABB-minus-ABAB",log1p(float(lo-1))/432,log1p(float(hi-1))/432)
    assert hi<1 or lo>1
    return tri,pair,(ul,uh),(vl,vh)
if __name__=="__main__":
    report(Fraction(9,41))
    K=Fraction(221654626,10**9)
    x=2*K
    term=Fraction(1);approx=term
    for k in range(1,27):
        term*=x/k;approx+=term
    tail=term*x/27/(1-x/28)
    grid=10**16
    Q=(Fraction((approx*grid).__floor__(),grid),Fraction(((approx+tail)*grid).__ceil__(),grid))
    L,H=(report((q-1)/(q+1)) for q in Q)
    gain=L[0][0]**2/H[1][1]**3
    sig=L[2][0]/H[3][1]
    assert gain>1 and sig>1
    print("same K lower bounds: packing gain",log(float(gain))/216,
          "triangle word sign",log1p(float(sig-1))/432)
