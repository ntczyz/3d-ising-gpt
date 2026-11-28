"""Noncommutative order-six Ising band projector, and integer evaluation on a ladder."""
from collections import Counter
from functools import lru_cache
from itertools import combinations

from Jet36 import merge, times, I, block, ladder

def templates(order=6):
    ds=tuple(range(-order,order+1,2))
    V={(0,0):I}; W={0:I}
    def v(d,n): return V.get((d,n),{})
    def JV(l,n):
        acc={}
        for r in ds:
            for a in range(n+1):
                acc=merge(acc,times(block(l,r,a),v(r,n-a)))
        return acc
    for n in range(1,order+1):
        for l in ds:
            if -n<=l<0:
                val=JV(l,n+l)
                for a in range(1,n): val=merge(val,times(v(l,n-a),W[a]),-1)
                V[l,n]=val
        for l in reversed(ds):
            if 0<l<=n:
                val={}
                for a in range(n-l+1): val=merge(val,times(v(l,n-l-a),W[a]))
                V[l,n]=merge(val,JV(l,n),-1)
        W[n]=JV(0,n)
    u=[]
    for n in range(order+1):
        row={}
        for d in ds:
            for a in range(n+1):
                row=merge(row,times({((a,d),):1},v(d,n-a)))
        for i in range(n): row=merge(row,times(u[i],W[n-i]),-1)
        u.append(row)
    # g[d,n] = [t^n] u(t) V_d(t)^T, for each adjacent nonzero grade.
    g={}
    for d in (-2,2):
        for n in range(2,5):
            out={}
            for a in range(n-1):
                vt={tuple((h,-delta) for h,delta in reversed(w)):c for w,c in v(d,n-a).items()}
                out=merge(out,times(u[a],vt))
            g[d,n]=out
    return u,g

def contractions():
    u,g=templates()
    return [(2,u[0],u[6]),(2,u[1],u[5]),(2,u[2],u[4]),(1,u[3],u[3])] + [
        term for d in (-2,2) for term in [(-2,g[d,2],g[d,4]),(-1,g[d,3],g[d,3])]]

def families():
    from itertools import product
    result=Counter()
    for mult,one,two in contractions():
        for (a,va),(b,vb) in product(one.items(),two.items()):
            def spec(w): return (w[0][0],w[1:],1)
            def final(w):return sum(d for h,d in w)
            assert final(a)==final(b)
            result[(final(a),*sorted([spec(a),spec(b)]))]+=mult*va*vb
    return [(v,*p) for p,v in result.items() if v]

def evaluate(w):
    """Exact integer contraction on even sources; exploit row/column reflection and flip symmetry for the ladder."""
    import numpy as np
    from scipy.sparse import csr_matrix
    n=2*w
    full=1<<n
    size = np.fromiter((s.bit_count() for s in range(full)),np.int16)
    edges=[(1<<a)|(1<<b) for a,b in ladder(w)]
    signed=np.zeros((w+7,full),dtype=np.int64);signed[0,0]=1
    masks=np.arange(full)
    for e in edges:
        signed[1:]-=signed[:-1,masks^e]
    def transforms(s):
        mirror=sum(((s>>(2*i))&3)<<(2*(w-1-i)) for i in range(w))
        swap=lambda b: ((b&sum(1<<(2*i) for i in range(w)))<<1) | ((b&sum(2<<(2*i) for i in range(w)))>>1)
        return sorted({s,mirror,swap(s),swap(mirror)})
    blocks=[]
    for k in range(0,n+1,2):
        src=masks[size==k]
        seen=set(); fam=[]
        for val in src:
            s=int(val)
            if s in seen:continue
            members=transforms(s); seen.update(members);fam.append(members)
        reps=np.array([o[0] for o in fam],dtype=np.int64)
        channels=[np.array([o[j] if j<len(o) else -1 for o in fam],dtype=np.int64) for j in range(4)]
        blocks.append((reps,channels,np.array([len(o) for o in fam],dtype=np.int64)))
    u,g=templates()
    spec=[*u,*g.values()]
    @lru_cache(None)
    def transform(src,delta,h):
        dest=src+delta//2
        r=blocks[dest][0]
        c=blocks[src][1]
        out=np.zeros((len(r),len(c[0])),dtype=np.int64)
        for ch in c:
            valid=ch>=0
            out[:,valid]+=signed[h,r[:,None]^ch[valid][None,:]]*(-1)**h
        return csr_matrix(out)
    @lru_cache(None)
    def word(seq):
        if len(seq)==1:
            a,_=seq[0]
            return [signed[j+a,b[0]] for j,b in enumerate(blocks)]
        h,delta=seq[-1]
        orig=word(seq[:-1])
        vals=[]
        for j,b in enumerate(blocks):
            src=j-delta//2
            vals.append(transform(src,delta,h)@orig[src] if 0<=src<=w else np.zeros(len(b[0]),dtype=np.int64))
        return vals
    vals=[]
    maxentry=0
    for terms in spec:
        out=[np.zeros(len(block[0]),dtype=np.int64) for block in blocks]
        for seq,c in terms.items():
            for j,v in enumerate(word(seq)):
                maxentry=max(maxentry,int(abs(v).max()))
                out[j]+=c*v
        vals.append(out)
    def dot(a,b,j):
        return sum(int(v)*int(u)*int(m) for v,u,m in zip(a,b,blocks[j][2]))
    ans=[]
    for j in range(w+1):
        num=(2*dot(vals[0][j],vals[6][j],j)+2*dot(vals[1][j],vals[5][j],j)+
             2*dot(vals[2][j],vals[4][j],j)+dot(vals[3][j],vals[3][j],j))
        for d,start in [(-2,7),(2,10)]:
            idx=j+d//2
            if 0<=idx<=w:
                num-=2*dot(vals[start][idx],vals[start+2][idx],idx)+dot(vals[start+1][idx],vals[start+1][idx],idx)
        ans.append(num)
    # bound each intermediate dense/sparse multiplication independently of cancellations
    assert maxentry*max(1,len(edges))**6*max(1,max(sum(abs(c) for c in part.values()) for part in spec))<2**63
    return ans
if __name__=='__main__':
    import sys
    for w in range(1,int(sys.argv[1])+1):
        print(w,evaluate(w),flush=True)
