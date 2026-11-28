"""Noncommutative order-four Ising band projector, and integer evaluation on a ladder."""
from collections import Counter
from functools import lru_cache
from itertools import combinations

def merge(a,b,sign=1):
    c=Counter(a)
    for k,v in b.items(): c[k]+=sign*v
    return {k:v for k,v in c.items() if v}

def times(a,b):
    c=Counter()
    for w1,x in a.items():
        for w2,y in b.items(): c[w1+w2]+=x*y
    return {k:v for k,v in c.items() if v}

I={():1}
def block(l,r,n):
    h=n+(r-l)//2
    if n<0 or h<0 or 2*h<abs(r-l): return {}
    if h==0: return I if l==r else {}
    return {((h,r-l),):(-1)**h}

def templates(order=4):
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
    # norm subtraction: row u0 V[2]^T; V[2] starts at offset ±2, ends at zero.
    g=[]
    for d in (-2,2):
        vt={tuple((h,-delta) for h,delta in reversed(w)):c for w,c in v(d,2).items()}
        g.append(times(u[0],vt))
    return u,g

def ladder(w):
    return [(2*i,2*i+1) for i in range(w)]+[(i,i+2) for i in range(2*w-2)]

def evaluate(w,all_rows=False):
    from itertools import chain
    import numpy as np
    u,g=templates()
    es=[(1<<a)|(1<<b) for a,b in ladder(w)]
    n=2*w; N=1<<n
    sizes=np.array([s.bit_count() for s in range(N)],dtype=np.int16)
    all_s=np.arange(N)
    signed=np.zeros((w+5,N),dtype=np.int64)
    signed[0,0]=1
    for e in es:
        signed[1:]-=signed[:-1,all_s^e]
    masks={}
    for h in range(1,5):
        masks[h]=[(int(s),int(signed[h,s])*(-1)**h) for s in np.flatnonzero(signed[h])]
    out=[]
    for k in range(2,n+1,2):
        states={d:all_s[sizes==k+d] for d in range(-8,9,2)}
        # Local grading gives fixed start and finish grade for every word.
        # Products act left-to-right (first operand is a row).
        @lru_cache(None)
        def apply(word):
            (a,d),*steps=word
            if not steps:
                if k+d<0 or k+d>n: return np.zeros(0,dtype=np.int64)
                return signed[(k+d)//2+a,states[d]]
            h,delta=steps[-1]
            old=d+sum(z for _,z in steps[:-1]); new=old+delta
            src=apply(word[:-1])
            dest=states[new]
            res=np.zeros(len(dest),dtype=np.int64)
            if not len(src) or not len(dest):return res
            expanded=np.zeros(N,dtype=np.int64)
            expanded[states[old]]=src
            for xor,m in masks[h]: res+=m*expanded[dest^xor]
            return res
        def row(terms):
            val=0
            for word,c in terms.items(): val=val+c*apply(word)
            return val
        rows=[row(T) for T in u]; gram=[row(T) for T in g]
        dot=lambda a,b:int(np.dot(a,b))
        out.append((dot(rows[0],rows[0]),2*dot(rows[0],rows[2])+dot(rows[1],rows[1]),
                    2*dot(rows[0],rows[4])+2*dot(rows[1],rows[3])+dot(rows[2],rows[2])-sum(dot(v,v) for v in gram)))
    return out

if __name__=='__main__':
    import sys
    u,g=templates()
    print('template counts:',list(map(len,u)),list(map(len,g)),flush=True)
    for w in range(1,int(sys.argv[1]) + 1 if len(sys.argv)>1 else 7):
        print(w,evaluate(w),flush=True)
