"""Direct even-source algorithm using only the physical one-edge toggle matrix.
Newton's identity expands h distinct edges into projected one-edge paths.
"""
from collections import Counter,defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial,gcd
from Jet37 import templates

def expand(w):
    M=3*w-2
    @lru_cache(None)
    def edge(h,d):
        if abs(d)>2*h:return {}
        if h==0:return {():1} if d==0 else {}
        vals=Counter()
        for e in (-2,0,2):
            for p,c in edge(h-1,d-e).items(): vals[p+(e,)]+=c
        if h>=2:
            for p,c in edge(h-2,d).items(): vals[p]-=(M-h+2)*c
        return {p:Fraction(c,h) for p,c in vals.items() if c}
    u,g=templates()
    forms=[]
    for polynomial in [*u,*g.values()]:
        out=Counter()
        for word,weight in polynomial.items():
            a,d=word[0]
            paths={(a,):weight}
            for h,inc in word[1:]:
                response=edge(h,inc)
                tmp=Counter()
                for v,t in paths.items():
                    for p,c in response.items():tmp[v+p]+=t*c
                paths=tmp
            out.update(paths)
        forms.append({p:int(c*720) for p,c in out.items() if c})
        assert all(c*720==int(c*720) for c in out.values())
    return forms

def layers(forms):
    # Trie compression: merge prefixes whose remaining labelled continuations
    # are identical up to an integer scale factor, at each physical edge depth.
    order=max(len(p) for poly in forms for p in poly)
    cur=defaultdict(dict)
    for j,poly in enumerate(forms):
        for p,c in poly.items():cur[p][j]=c
    prev={}
    steps=[None]*order
    for d in range(order,0,-1):
        words={p[:d] for p in cur if len(p)>=d}
        tree={}
        reg={}
        for p in sorted(words):
            branches=tuple((a,prev[p+(a,)]) for a in (-2,0,2) if p+(a,) in prev)
            ends=tuple(sorted(cur.get(p,{}).items()))
            coeffs=[m for a,(key,m) in branches]+[m for j,m in ends]
            common=0
            for c in coeffs: common=gcd(common,abs(c))
            if coeffs and coeffs[0]<0:common*=-1
            signature=(tuple((a,k,m//common) for a,(k,m) in branches),tuple((j,m//common) for j,m in ends))
            if signature not in reg:reg[signature]=len(reg)
            tree[p]=(reg[signature],common)
        steps[d-1]=list(reg.keys())
        prev=tree
    return prev,steps

def solve(w):
    import numpy as np
    from scipy.sparse import csr_matrix
    from Jet37 import ladder
    if not 0<=w<=10: raise ValueError("direct integer certificates support 0≤W≤10")
    n=2*w; N=1<<n
    full=np.arange(N,dtype=np.int64)
    count=np.fromiter((i.bit_count() for i in range(N)),dtype=np.int8,count=N)
    mirror=0*full
    for j in range(w): mirror|=((full>>(2*j))&3)<<(2*(w-j-1))
    top=sum(1<<(2*j) for j in range(w)); bottom=2*top
    def swap(z):return ((z&top)<<1)|((z&bottom)>>1)
    canon=np.minimum(np.minimum(full,mirror),np.minimum(swap(full),swap(mirror)))
    reps=full[(canon==full)&((count%2)==0)]
    index=np.zeros(N,dtype=np.int32);index[reps]=np.arange(len(reps),dtype=np.int32)
    orbit=index[canon]
    mult=np.bincount(orbit[(count%2)==0],minlength=len(reps))
    masks=[(1<<i)|(1<<j) for i,j in ladder(w)]
    src=reps[None,:]^np.array(masks,dtype=np.int64)[:,None]
    delta=count[reps][None,:]-count[src]
    adj={}
    for d in (-2,0,2):
        edge,dest=np.nonzero(delta==d)
        adj[d]=csr_matrix((np.ones(len(dest),dtype=np.int64),(dest,orbit[src[edge,dest]])),shape=(len(reps),len(reps)))
    del src,delta,edge,dest
    # A direct subset table for the initial dense coefficient at each even source.
    signed=np.zeros((w+7,N),dtype=np.int64);signed[0,0]=1
    for e in masks:signed[1:]-=signed[:-1,full^e]
    leaves,steps=layers(expand(w))
    vec=[np.zeros(len(reps),dtype=np.int64) for _ in steps[0]]
    limit=2**62
    def absmax(v):return int(np.max(np.abs(v)))
    def add(dst,v,c):
        assert absmax(v)*abs(c)+absmax(dst)<limit
        dst+=c*v
    for (a,),(key,c) in leaves.items():
        v=signed[count[reps]//2+a,reps]
        add(vec[key],v,c)
    del signed
    out=[np.zeros(len(reps),dtype=np.int64) for j in range(13)]
    for depth,layer in enumerate(steps):
        nxt=[np.zeros(len(reps),dtype=np.int64) for _ in (steps[depth+1] if depth+1<len(steps) else [])]
        for v,(branches,ends) in zip(vec,layer):
            for j,c in ends:add(out[j],v,c)
            for d,k,c in branches:
                assert len(masks)*absmax(v)<limit
                prod=adj[d]@v
                add(nxt[k],prod,c)
        vec=nxt
    assert all(np.all(v%720==0) for v in out)
    vals=[v//720 for v in out]
    ans=[]
    for j in range(w+1):
        def dot(a,b,offset=0):
            ok=count[reps]==2*j+offset
            return sum(int(v)*int(u)*int(m) for v,u,m in zip(vals[a][ok],vals[b][ok],mult[ok]))
        ans.append(2*dot(0,6)+2*dot(1,5)+2*dot(2,4)+dot(3,3)
                   -2*dot(7,9,-2)-dot(8,8,-2)-2*dot(10,12,2)-dot(11,11,2))
    return ans


if __name__=='__main__':
    from pathlib import Path
    import json
    rows=[solve(w) for w in range(11)]
    assert rows==json.loads(Path(__file__).with_name('Direct37Rows.json').read_text())
    for w,row in enumerate(rows):print(w,row)
