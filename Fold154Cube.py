"""Integer check of mixed finite parity currents on the physical 2x2x2 cube."""
from fractions import Fraction
from math import log
from pathlib import Path
import json

def subsets(o):
    u=o
    while True:
        yield u
        if not u:return
        u=(u-1)&o

def cube(q):
    t=(q*q-1)/(q*q+1)
    a,b=t.numerator,t.denominator
    edges=[(i,i^(1<<l)) for l in range(3) for i in range(8) if not i&(1<<l)]
    n=len(edges)
    S=[3,9,129]  # vertex 0 paired with 1,3,7
    parity=[]
    for mask in range(1<<n):
        d=0
        for idx,(i,j) in enumerate(edges):
            if mask>>idx&1:d^=(1<<i)|(1<<j)
        parity.append(d)
    # Each vertex of the cube has three external bonds to +.
    e=(b**3+3*b*a*a)
    f=(3*b*b*a+a**3)
    outside=[f**m.bit_count()*e**(8-m.bit_count()) for m in range(256)]
    Z=[0]*256
    U=[0]*256
    for y,d in enumerate(parity):
        val=a**y.bit_count()*b**(n-y.bit_count())
        U[d]+=val
        for s in [0]+S: Z[s]+=val*outside[s^d]
    z=U[0]*Z[0]
    total=marked=contact=0
    linked=[0]*3
    sep=[0]*3
    support=0
    for o in range(1<<n):
        comp=[1<<i for i in range(8)]
        for idx,(i,j) in enumerate(edges):
            if o>>idx&1:
                group=comp[i]|comp[j]
                for k in range(8):
                    if group>>k&1: comp[k]=group
        beta=o.bit_count()-8+len(set(comp))
        c=(1<<beta)*(b*b-a*a)**(n-o.bit_count())
        wt=[c*(a*a)**(o.bit_count()-k)*(a*b)**k for k in range(o.bit_count()+1)]
        idxs=[l for l,s in enumerate(S) if not (s & ~comp[0])]
        for u in subsets(o):
            support+=1
            d=parity[u]
            w=wt[u.bit_count()]
            val=w*outside[d]
            total+=val
            if comp[0]&d:marked+=val
            if comp[0]!=comp[1] and comp[0]&d and comp[1]&d:contact+=val
            for l,s in enumerate(S):
                if l in idxs:
                    linked[l]+=val
                else:
                    assert (d^s)&comp[0] and (d^s)&comp[s.bit_length()-1]
                    sep[l]+=w*outside[d^s]
    assert support==3**12 and total==z
    rows=[]
    for l,s in enumerate(S):
        r=l+1
        assert linked[l]==U[s]*Z[s]
        assert sep[l]==U[0]*Z[s]-U[s]*Z[0]
        assert a**r*sep[l]<=b**r*marked
        rows.append(dict(distance=r,Gplus=Z[s]/Z[0],Gfree=U[s]/U[0],
                         same=linked[l]/z,gap=sep[l]/z,scaled_gap=float(t**r*Fraction(sep[l],z))))
    return dict(q=str(q),t=str(t),K=log(float(q)),support=support,source_free_weight=z,
                marked=marked/z,adjacent_distinct_marked=contact/z,pairs=rows)

if __name__=='__main__':
    text=json.dumps(cube(Fraction(2349,1882)),indent=2)
    Path('Fold154Cube.json').write_text(text+'\n',encoding='utf-8')
    print(text)
