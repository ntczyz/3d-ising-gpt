"""True 3-D cubic graph coefficient, independent of the isolated-plane contraction."""
from functools import lru_cache
from itertools import combinations,permutations
from math import comb
from pathlib import Path
import json
import numpy as np
from LocalBond147 import base,D,edge,dist

@lru_cache(None)
def signature(edges):
    vertices=sorted(set(base)|{p for e in edges for p in e})
    extra=[v for v in vertices if v not in base]
    def labels(flip,ps):
        xy=tuple(reversed(base)) if flip else base
        pos={x:i for i,x in enumerate(xy+ps)}
        return tuple(sorted((1<<pos[x])^(1<<pos[y]) for x,y in edges))
    return (len(vertices),min(labels(f,q) for f in (0,1) for q in permutations(extra)))

@lru_cache(None)
def raw(n,sig):
    k,edges=sig
    rows=np.arange(1<<k)
    size=[[i for i in rows if int(i).bit_count()==j] for j in range(k+1)]
    deg=2*n+4
    # Two exterior layers at both ends; an excursion beyond them cannot occur
    # at an excess of four edges over the two crossing paths.
    values=[]
    for bottom,top in [(False,False),(True,True),(True,False),(False,True)]:
        v=np.zeros((len(rows),deg+1),dtype=object)
        v[0,0]=1
        for z in range(-2,n+3):
            if (z==0 and bottom) or (z==n and top):
                v=v[rows^3].copy()
            for h in edges:
                v[:,1:]=v[:,1:]+v[rows^h,:-1]
            if z!=n+2:
                for j,ix in enumerate(size[1:],1):
                    if j<=deg:v[ix,j:]=v[ix,:deg+1-j]
                    v[ix,:j]=0
        values.append(v[0])
    z,g4,g0,g1=values
    d=np.convolve(z,z)[:deg+1]
    r=(np.convolve(z,g4)-np.convolve(g0,g1))[:deg+1]
    h=[]
    for j in range(deg+1):
        h.append(r[j]-sum(h[i]*d[j-i] for i in range(j)))
    return np.array(h,dtype=object)

def support_list():
    roots=set(base)
    def near(p):
        return {edge(p,(p[0]+dx,p[1]+dy)) for dx,dy in D}
    adjacent=set.union(*(near(p) for p in roots))
    supports={()}|{(e,) for e in adjacent}
    for e in adjacent:
        for f in (adjacent|near(e[0])|near(e[1]))-{e}:
            supports.add(tuple(sorted((e,f))))
    for x,y in roots:
        for dx in [-1,1]:
            for dy in [-1,1]:
                verts=[(x,y),(x+dx,y),(x+dx,y+dy),(x,y+dy)]
                supports.add(tuple(sorted(edge(p,q) for p,q in zip(verts,verts[1:]+verts[:1]))))
    return sorted(supports)

def verify(n,supports):
    x=np.zeros(2*n+5,dtype=object)
    for support in supports:
        for j in range(len(support)+1):
            sign=(-1)**(len(support)-j)
            for sub in combinations(support,j):
                x+=sign*raw(n,signature(sub))
    N=n+1
    expected=[0]*(2*n)+[1,0,N*(3*n-1),0,-8+40*comb(N,2)+126*comb(N,3)+112*comb(N,4)]
    assert list(x)==expected,(n,x,expected)
    return expected[-5:]

if __name__=='__main__':
    support=support_list()
    out={'supports':{k:sum(len(s)==k for s in support) for k in (0,1,2,4)},
         'exact_3d':{n:verify(n,support) for n in range(1,9)}}
    print(out)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
