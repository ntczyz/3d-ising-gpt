"""Check the cross-band shell relation with planar Ising correlations
and direct infinite-height 3D transfer. All displayed coefficients are integers.
The only int64 arrays count edge subsets of at most 22 edges.
"""
from collections import Counter
from pathlib import Path
from itertools import combinations
from time import perf_counter
from math import comb
import json
import numpy as np
from hashlib import sha256
from Shell188 import B,bulk,diamond,choose_column
from Check188 import probe,examine,data,D,low_pairs
from Fast188 import from_graph

def J(k,n):
    return (4*(bulk(k+1,n+2)-2*bulk(k+1,n+1)+bulk(k+1,n))
             +8*bulk(k,n+2)+8*choose_column(n+1,2*k))

def planar(horizontal,vertical,include,last=8):
    # All vertices of the rectangle of shortest paths plus any missing leaves.
    # The root (0,0) has been removed along with the other root and its spokes.
    z=(horizontal,vertical)
    k=sum(z)-1
    d=2*k
    nodes=[(1,0),(0,1),(0,-1)]
    nodes.extend(sorted({(x,y) for x in range(horizontal+1) for y in range(vertical+1)}
                   -set(nodes)-{(0,0)}))
    if not include:nodes.remove(z)
    m=len(nodes)
    edges=[(1<<i)|(1<<j) for i,(x,y) in enumerate(nodes)
           for j,(u,v) in enumerate(nodes) if i<j and abs(x-u)+abs(y-v)==1]
    assert len(edges)<=22
    table=np.zeros((d+1,1<<m),dtype=np.int64)
    table[0,0]=1
    idx=np.arange(1<<m)
    for e in edges:
        table[1:]+=table[:-1,idx^e]
    # Convert to arbitrary-precision integers before divisions, powers and products.
    z0=[int(x) for x in table[:,0]]
    pairs=np.array([(1<<i)|(1<<j) for i,j in combinations(range(m),2)])
    def normalized(masks):
        val=table[:,masks].astype(object)
        for r in range(1,d+1):
            for l in range(1,r+1):
                if z0[l]:val[r]-=z0[l]*val[r-l]
        return val
    E=normalized(pairs)
    C=normalized(pairs[:,None]^pairs[None,:])
    for r in range(d+1):
        for i in range(r+1):
            C[r]-=np.outer(E[i],E[r-i])
    assert np.array_equal(C[0],np.eye(len(pairs),dtype=object))
    v=np.array([2 if a in (3,5,6) else 0 for a in pairs],dtype=object)
    y=[v]+[v*0 for _ in range(d)]
    out=[]
    for power in range(last+4):
        out.append([int(v@y[r]) for r in range(d+1)])
        y=[sum(C[j]@y[r-j] for j in range(r+1)) for r in range(d+1)]
    return out

def check_planar(k,last=8):
    R=k+1
    cuts={}
    total=[0]*(last+1)
    for y in range(R//2+1):
        x=R-y
        mult=6 if y==0 else (4 if x==y else 8)
        plus=planar(x,y,True,last)
        minus=planar(x,y,False,last)
        assert all(a[:-1]==b[:-1] for a,b in zip(plus,minus))
        delta=[a[-1]-b[-1] for a,b in zip(plus,minus)]
        diffs=[(-1)**i*D(delta,i) for i in range(2*k+1)]
        cuts[f'{x},{y}']=dict(multiplicity=mult,m_in_0_to_last_plus_3=delta,Newton_m=diffs)
        total=[v+mult*c for v,c in zip(total,delta[3:])]
    assert total==[J(k,n) for n in range(last+1)],(k,total)
    return dict(per_point=cuts,by_n=total)

def replay_zero(fast):
    boxes={}
    for k,box in fast['boxes'].items():
        w,h=map(int,k.split('x'))
        roots={}
        es=[(1<<i)^(1<<(i+d)) for i in range(w*h) for d,ok in ((1,i%w+1<w),(w,i//w+1<h)) if ok]
        for xy in box['orbits']:
            x,y=map(int,xy.split(','))
            roots[xy]=3<<(x+w*y)
        zero=from_graph(w*h,es,roots,12,0,True)
        boxes[k]=[sum(box['orbits'][xy]['multiplicity']*z[0][r] for xy,z in zero.items()) for r in range(7)]
    def collect(R,r):
        return sum((-1)**d*comb(3,d)*boxes[f'{2+i}x{1+R-d-i}'][r]
                    for d in range(4) for i in range(R-d+1))
    low=[data('Loop')['c0'][str(2*r)] for r in range(1,6)]
    assert low==[collect(r-1,r) for r in range(1,6)]==[collect(6,r) for r in range(1,6)]
    assert collect(5,6)==collect(6,6)
    return [1]+low+[collect(5,6)],boxes

def q22start(raw):
    # k=2,n=0. The lower band is killed by order 13.
    # For the tested complete two-shell inputs the other two
    # contributions are -13*1512 and choose(13,2)*24.
    return D(raw,13)+13*1512-comb(13,2)*24

def checks3():
    fast=data('Fast')
    base=diamond(2)
    tests={}
    for outer in [[],[(-3,0)],[(0,3)],[(-1,2)],[(-2,1)],[(0,3),(1,3)],[(-3,0),(-2,1)]]:
        pts=base|set(outer)
        z=probe(pts,6,14)
        check=examine(low_pairs(pts),z)
        assert check['Q0']==776
        col=[v[6] for v in z]
        tests[str(outer)]=dict(outer=outer,A2=[a[2] for a in z],A3=[a[3] for a in z],
                A6=col,Q22=q22start(col),D13=D(col,13),c0=z[0])
    zero,boxes=replay_zero(fast)
    col=[zero[6]]+[z[6] for z in fast['M']]
    tests['bulk']=dict(A6=col,c0=zero,Q22=q22start(col),D13=D(col,13))
    for k,t in tests.items():
        if k=='bulk':continue
        x=sum(int(a in (0,1) or b==0) for a,b in t['outer'])
        y=len(t['outer'])-x
        assert t['A2']==tests['[]']['A2']
        assert t['A3'][1]-tests['[]']['A3'][1]==x+21*y
        assert t['Q22']-tests['[]']['Q22']==40*x+472*y
    assert tests['bulk']['Q22']-tests['[]']['Q22']==J(2,0)
    return dict(runs=tests,boxes=boxes)

def main():
    t0=perf_counter()
    p={}
    for k in range(1,6):
        p[k]=check_planar(k)
        print('planar k',k,'J_k(0..2)',p[k]['by_n'][:3],round(perf_counter()-t0,2),flush=True)
    assert p[1]['by_n'][0]==776-248
    t=checks3()
    print('3D Q22(0)',[(k,a['Q22']) for k,a in t['runs'].items()],flush=True)
    res=dict(planar=p,three_dimensional=t)
    raw=(json.dumps(res,indent=1)+'\n').encode()
    path=Path('Cross188.json')
    if path.exists() and path.read_bytes()!=raw:raise ValueError('new data differ')
    path.write_bytes(raw)
    print('sha256',sha256(raw).hexdigest(),flush=True)

if __name__=='__main__':
    if not __debug__: raise ValueError('assertions are required')
    main()
