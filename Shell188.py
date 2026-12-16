"""Round 188. Exact first contribution at transverse radius R.
Two independent calculations:
 - delete the outer region, recompute the inner transfer from all its edges,
   compare with the previously frozen uncut rectangular transfer;
 - enumerate pairs of shortest walks, compute the forbidden height coincidences.
The full-layer formula uses binomial and Catalan numbers only.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import json

from Fast188 import from_graph
from Neighborhood188 import a,b,around,rectangle,bit_graph

def dist(z):
    x,y=z
    return min(abs(x),abs(x-1))+abs(y)

def diamond(r):
    return {(x,y) for x in range(-r,r+2) for y in range(-r,r+1) if dist((x,y))<=r}

def choose_column(n,d):
    return comb(n+d,d)

def raw_pair_shape(points,R):
    prev={a:[(a,)],b:[(b,)]}
    for i in range(1,R+1):
        level=defaultdict(list)
        for x in prev:
            for y in around(x)&points:
                if dist(y)==i:
                    level[y].extend(p+(y,) for p in prev[x])
        prev=level
    hist=Counter()
    for z,paths in prev.items():
        for p,q in product(paths,repeat=2):
            assert p[0]==q[0] and p[-1]==q[-1]==z
            last=max(i for i in range(R) if p[i]==q[i])
            hist[last]+=1
    return [hist[i] for i in range(R)]

def B(k): return comb(2*k,k)
def cat(k): return B(k)//(k+1)
def full_hist(R):
    return [8*B(i)*cat(R-1-i)-2*int(i==R-1) for i in range(R)]
def shell(hist,n):
    R=len(hist)
    return sum(v*(choose_column(n,2*R)-choose_column(n,2*i+1)) for i,v in enumerate(hist))
def bulk(R,n):
    return shell(full_hist(R),n)
def closed_first(R):
    return 4*(4**R-B(R))-2

def direct(points,order,last):
    edge,edges=bit_graph(points)
    return from_graph(len(points),edges,{'r':edge},2*order,last)['r']

def crosscheck():
    raw=Path('Fast188.json').read_bytes()
    assert sha256(raw).hexdigest()=='ea525f5b34ea1e725593bd87d5278dc9d6f4fa545e7e50a12046366fa4f7bcbf'
    src=json.loads(raw)
    assert src['source_sha256']==sha256(Path('Fast188.py').read_bytes()).hexdigest()
    start=perf_counter()
    by_r={}
    for R in range(1,7):
        computed={}
        total=[0]*14
        for name,box in src['boxes'].items():
            w,h=map(int,name.split('x'))
            if w+h!=R+3: continue
            for xy,rec in box['orbits'].items():
                x,y=map(int,xy.split(','))
                P=rectangle(w,h,x,y)
                inside={z for z in P if dist(z)<R}
                if inside==P:continue
                assert all(dist(z)==R for z in P-inside)
                hist=raw_pair_shape(P,R)
                rows=direct(inside,R,14)
                assert all(v[:R]==w1[:R] for v,w1 in zip(rec['M'],rows))
                delta=[v[R]-w1[R] for v,w1 in zip(rec['M'],rows)]
                assert delta==[shell(hist,n) for n in range(1,15)],(name,xy,delta,hist)
                total=[v+rec['multiplicity']*u for v,u in zip(total,delta)]
                computed[name+':'+xy]=dict(removed=sorted(P-inside),last_meeting=hist,
                      multiplicity=rec['multiplicity'],inner=[z[R] for z in rows],increments=delta)
        assert total==[bulk(R,n) for n in range(1,15)]
        # Direct check against the true inner diamond without rectangular summation.
        if R<=3:
            rows=direct(diamond(R-1),R,14)
            assert all(v[:R]==w[:R] for v,w in zip(src['M'],rows))
            assert total==[v[R]-w[R] for v,w in zip(src['M'],rows)]
        inside=[r[R]-t for r,t in zip(src['M'],total)]
        print('R',R,'inner(1)',inside[0],'increment(1)',total[0],'total(1)',src['M'][0][R],
              'boxes',len(computed),'t',round(perf_counter()-start,1),flush=True)
        by_r[R]=dict(pairs=full_hist(R),inner=inside,outer=total,cuts=computed)
    return by_r

def gf_check(m=24,n=28):
    import numpy as np
    # Clear both square roots of the proposed closed form.
    tab=np.zeros((m+1,n+1),dtype=object)
    for r in range(1,m+1):
        for j in range(n+1):
            tab[r,j]=bulk(r,j)
    def mul(a,b):
        out=np.zeros_like(a)
        for u,v in zip(*np.nonzero(a)):
            out[u:,v:]+=a[u,v]*b[:m+1-u,:n+1-v]
        return out
    def sq(a): return mul(a,a)
    one=np.zeros_like(tab);one[0,0]=1
    x=one*0;x[1,0]=1
    y=one*0;y[0,1]=1
    l=one-y
    D=sq(l)-x
    theta=mul(D,mul(l,tab)+4*one)+2*mul(x,y)
    diff=mul(sq(l)-4*x,sq(theta))-16*mul(sq(D),one-4*x+sq(y))
    assert not np.any(sq(diff)-mul(sq(32*mul(sq(D),y)),one-4*x))
    # Also verify the sign of the unsquared expansion.
    z=one.copy()
    for k in range(1,m+1):
        z[k,0]=-2*cat(k-1)
    rootInv=one.copy()
    for k in range(m+1):
        for j in range(n+1):
            rootInv[k,j]=B(k)*choose_column(j,2*k)
    assert not np.any(mul(sq(l)-4*x,sq(rootInv))-one)
    assert not np.any(theta-4*mul(D,mul(z-y,rootInv)))
    return dict(max_r=m,max_n=n,coefficients=(m+1)*(n+1))

def main():
    for r in range(1,101):
        assert sum(full_hist(r))==4*B(r)-2
        assert bulk(r,1)==closed_first(r)
        if r<=10:
            assert raw_pair_shape(diamond(r),r)==full_hist(r)
    print('Shortest pairs through R=10, scalar law through R=100',flush=True)
    result=dict(gf=gf_check(),table=crosscheck())
    out=Path('Shell188.json')
    raw=(json.dumps(result,indent=1)+'\n').encode()
    if out.exists() and out.read_bytes()!=raw: raise ValueError('saved shell data differ')
    out.write_bytes(raw)
    print('sha256',sha256(raw).hexdigest())

if __name__=='__main__':
    if not __debug__: raise ValueError('assertions needed')
    main()
