"""Compute genuinely j-axis high-field coefficients by connected supports.

The polynomial argument R=exp(4K) counts occupied internal bonds.
Positive degree k coefficients below are k times log coefficients.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from fractions import Fraction as Q
import json,sys

root=Path(__file__).resolve().parent

@cache
def nbr(t):
    return tuple(t[:i]+(x+d,)+t[i+1:] for i,x in enumerate(t) for d in (1,-1))

def animals(d,limit):
    zero=(0,)*d
    row={(zero,)}
    for k in range(1,limit+1):
        yield row
        if k==limit:break
        out=set()
        for s in row:
            cand={p for t in s for p in nbr(t)}
            cand.difference_update(s)
            for t in cand:
                if t>=zero:
                    out.add(tuple(sorted(s+(t,))))
                else:
                    out.add((zero,)+tuple(tuple(a-b for a,b in zip(u,t)) for u in s))
        row=out

def edgecode(s):
    pos={x:i for i,x in enumerate(s)}
    return tuple(sum(1<<pos[t] for t in nbr(x) if t in pos) for x in s)

@cache
def deleted(E,i):
    def drop(w):
        return (w & ((1<<i)-1)) | ((w>>(1+i))<<i)
    return tuple(drop(w) for j,w in enumerate(E) if j!=i)

def full(E):
    for i in range(1<<len(E)):
        yield i.bit_count(),sum((w&i).bit_count() for j,w in enumerate(E) if i>>j&1)//2

def subpoly(E,limit):
    # v[k] is [x^k] x d/dx log (sum_S x^|S| R^|E(S)|).
    count=Counter(full(E))
    v=[Counter() for _ in range(limit+1)]
    for k in range(1,limit+1):
        for (i,c),m in count.items():
            if i==0 or i>k:continue
            if i==k:v[k][c]+=i*m
            else:
                for d,w in v[k-i].items():v[k][d+c]-=m*w
    return v

@cache
def local(E,limit):
    # All subgraphs, not just connected ones, enter the site inclusion-exclusion.
    base=subpoly(E,limit)
    stack={E:1}
    vals=[Counter() for _ in range(limit+1)]
    for size in range(len(E),0,-1):
        nxt=Counter()
        for h,m in stack.items():
            u=base if size==len(E) else cached_sub(h,limit)
            for j in range(1,limit+1):
                for l,f in u[j].items():vals[j][l]+=m*f
            for i in range(len(h)):
                nxt[deleted(h,i)]-=m
        # Sequential deletion has counted each subset once per possible final removed vertex.
        step=len(E)-size+1
        for h in nxt:
            assert nxt[h]%step==0
            nxt[h]//=step
        stack=nxt
    assert not any(t for j in range(1,len(E)) for t in vals[j].values())
    return vals
cached_sub=cache(subpoly)

def clean(r):
    return [r[i] for i in range(max((j for j in r if r[j]),default=0)+1)]

def dimension(n,limit):
    rows=[[Counter() for _ in range(1+n)] for k in range(limit+1)]
    counts=[]
    for s,A in enumerate(animals(n,limit),1):
        shapes=Counter()
        for v in A:
            j=sum(any(col) for col in zip(*v))
            shapes[j,edgecode(v)]+=1
        counts.append(len(A))
        print('animals',n,s,len(A),'graph types',len(shapes),flush=True)
        for (j,e),m in shapes.items():
            cur=local(e,limit)
            for k in range(s,limit+1):
                for i,f in cur[k].items():rows[k][j][i]+=m*f
    for k in range(1,limit+1):
        for j,c in enumerate(rows[k]):
            for i in c:
                assert c[i]%comb(n,j)==0
                c[i]//=comb(n,j)
            if j>=k:assert not any(c.values())
        assert clean(rows[k][0])==[(-1)**(k-1)]
        if 2<=k<=n+1:
            assert clean(rows[k][k-1])==[2**(k-1)*k**(k-2)*comb(k-1,i)*(-1)**(k-1-i) for i in range(k)]
    return counts,[[clean(c) for c in row] for row in rows[1:]]


def spin_rows(jets,n):
    # U=1+sum q^(2nk) E_k(R) z^k, R=q^-2. Nearest bond only.
    result=[]
    for k,row in enumerate(jets,1):
        v=Counter()
        for j,P in enumerate(row):
            for d,b in enumerate(P):v[d]+=comb(n,j)*b
        p=clean(v)
        E=[Q(4*(d-n*k)*b,n*k) for d,b in enumerate(p)]
        assert all(t.denominator==1 for t in E)
        result.append({'k':k,'klog':p,'bond':[int(t) for t in E]})
    return result

def build():
    if not __debug__:raise RuntimeError('assertions required')
    sizes,rows=dimension(3,7)
    result={'cubic_animals':sizes,'axis_rows':rows,'cubic':spin_rows(rows,3)}
    for f in (local,cached_sub,deleted):f.cache_clear()
    for n,last in [(1,7),(2,7),(4,5),(5,5)]:
        counts,v=dimension(n,last)
        assert all(row[:min(n,3)+1]==rows[i][:min(n,3)+1] for i,row in enumerate(v))
        result['dim_'+str(n)]={'counts':counts,'values':spin_rows(v,n)}
        for f in (local,cached_sub,deleted):f.cache_clear()
    return result

if __name__=='__main__':
    records=build()
    p=root/'Field192.json'
    payload=(json.dumps(records,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init'] and not p.exists():p.write_bytes(payload)
    if p.read_bytes()!=payload:raise ValueError('changed support table')
    print('verified',records['cubic'][-1])
