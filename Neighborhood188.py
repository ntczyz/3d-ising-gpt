"""Local pair prediction on arbitrary free induced square subgraphs.
No transfer matrix, fitting, or zero-distance value is used by predict().
One- and two-edge walk counts are the physical spin two-point coefficients
at orders 1 and 2 between distinct sites. Transverse sites are in one layer.
"""
from collections import Counter
from itertools import combinations
from math import comb
import json

a,b=(0,0),(1,0)
neighbors=[(-1,0),(0,1),(0,-1),(2,0),(1,1),(1,-1)]
shell2=[(-2,0),(3,0),(0,2),(0,-2),(1,2),(1,-2),(-1,1),(-1,-1),(2,1),(2,-1)]
def around(pt):
    x,y=pt
    return {(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
def rectangle(w,h,x,y):
    return {(i-x,j-y) for i in range(w) for j in range(h)}
def bit_graph(points):
    from itertools import chain
    names={s:1 << i for i,s in enumerate([a,b]+sorted(set(points)-{a,b}))}
    edges=[names[s]^names[t] for s in names for t in around(s) if s<t and t in names]
    return 3,edges

def low_pairs(points):
    assert {a,b}<=points
    A=(around(a)&points)-{b}
    B=(around(b)&points)-{a}
    rails=sum(len(around(p)&B) for p in A)
    core={a,b}|A|B
    def side(C):
        walks = Counter(z for p in C for z in points&around(p) if z not in core)
        assert all(m in (1,2) for m in walks.values())
        return [len(C),sum(walks.values()),sum(x*x for x in walks.values())]
    return [*side(A),*side(B),rails]

def predict(p,U,V,q,W,L,s):
    assert (V-U)%2==(L-W)%2==0
    k=(V-U)//2
    j=(L-W)//2
    c,d=comb(p,2),comb(q,2)
    h=comb(p,3)+comb(q,3)
    f=q*c+p*d
    g=comb(s,2)
    v2=4*(c+d)
    d1=16*h+4*f
    vd2=4*((2*p+q+1)*c+(2*q+p+1)*d)
    gd=-24*h-4*f
    A=8*((p-2)*(c+k)+(q-2)*(d+j)+g)
    l2=4*(c+d+p*(p-1)**2+q*(q-1)**2)
    Z=36*h+4*f+4*(s*(p+q-2)+4*g+(p-2)*V+U+(q-2)*L+W)
    X=d1+2*vd2
    Y=2*gd+A-l2
    value=(16*p-28)*c+(16*q-28)*d-20*h+72*g+12*s*(p+q-2)+12*((p-1)*U+(q-1)*W+4*((p-2)*k+(q-2)*j))
    assert value==X+3*Y+3*Z
    return dict(leading=v2, dot_d1=d1, dot_v_d2=vd2, dot_g_d1=gd, dot_A=A, dot_L=l2,
                dot_H2=Z, raw_coefficients=[X,Y,Z], Q_at_zero=value)

def compare(points):
    from Band188 import count
    args=low_pairs(points)
    pr=predict(*args)
    raw=count(*bit_graph(points))
    raw['dot_v_d2']=sum(raw['dot_v_d2'])
    for key in pr:
        assert pr[key]==raw[key],(sorted(points),args,key,pr[key],raw[key])
    return tuple(args)

def visible():
    # Only radius-2 sites touching an occupied first neighbor can affect a pair.
    for mask in range(64):
        near={v for i,v in enumerate(neighbors) if mask>>i&1}
        new=sorted(set(shell2)&set().union(*(around(v) for v in near)))
        for k in range(1<<len(new)):
            yield {a,b}|near|{v for i,v in enumerate(new) if k>>i&1}

if __name__=='__main__':
    hist=Counter(compare(P) for P in visible())
    bulk=low_pairs({a,b,*neighbors,*shell2})
    result=dict(effective_shapes=sum(hist.values()),distinct_low_inputs=len(hist),bulk_inputs=bulk,
        bulk_prediction=predict(*bulk))
    print(json.dumps(result,indent=2))
