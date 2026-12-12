"""Integer transfer for the full all-affine column.  q counts broken physical edges /4.
The two halves of the hexagon must use the same twists.
"""
from collections import Counter
from functools import lru_cache
from itertools import product,permutations
from math import prod
from pathlib import Path
import json
from Axis166 import grid, generators, rank

def planes(shape):
    # Independently construct the six directed surfaces and the three seams.
    f={}
    for i,j in permutations(range(3),2):
        for u in range(shape[i]):
            for v in range(shape[j]):
                f[i,j,u,v]=1<<len(f)
    out={}
    for a in grid(shape):
        for x in grid((2,2,2)):
            b=[(a[i]+x[i])%shape[i] for i in range(3)]
            q=sum(f[i,j,b[i],a[j]] for i,j in permutations(range(3),2))
            q+=sum(1<<(len(f)+i) for i in range(3) if x[i] and b[i]==0)
            out[tuple(2*k+l for k,l in zip(a,x))]=q
    return out,len(f)+3

def verify_kernel(shape):
    g,cols=generators(shape)
    six,w=planes(shape)
    d=rank(six.values())
    assert d==len(g)==rank(cols.values())==rank((six[k]<<d)|cols[k] for k in cols)
    assert w-d==2*sum(shape)-1
    return d

def direct(shape, offset=None):
    names,P=generators(shape)
    edge=[]
    offset=offset or set()
    for x in P:
        for axis in range(3):
            y=list(x)
            y[axis]=(y[axis]+1)%(2*shape[axis])
            y=tuple(y)
            edge.append((P[x]^P[y],(x in offset)^(y in offset)))
    cols=[sum(((q>>i)&1)<<j for j,(q,_) in enumerate(edge)) for i in range(len(names))]
    broken=sum(int(b)<<j for j,(_,b) in enumerate(edge))
    z=Counter()
    for t in range(1<<len(names)):
        if t:broken^=cols[(t&-t).bit_length()-1]
        z[broken.bit_count()]+=1
    return z

def sig(a):
    return tuple(len(a[0])-2*sum(x!=y for x,y in zip(v,w)) for v,w in zip(a,a[1:]+a[:1]))

@lru_cache(None)
def table(n,p):
    # independent exact recursion by appending a row and remembering the first
    rows=list(product((0,1),repeat=p))
    t=Counter()
    for start in rows:
        work=Counter({(start,(),(0,)*p):1})
        for _ in range(n-1):
            new=Counter()
            for (last,r,c),size in work.items():
                for row in rows:
                    dot=p-2*sum(a!=b for a,b in zip(row,last))
                    count=tuple(x+int(a!=b) for x,a,b in zip(c,row,row[1:]+row[:1]))
                    new[row,r+(dot,),count]+=size
            work=new
        for (last,r,c),size in work.items():
            dot=p-2*sum(a!=b for a,b in zip(start,last))
            end=tuple(n-2*(x+int(a!=b)) for x,a,b in zip(c,start,start[1:]+start[:1]))
            t[r+(dot,),end]+=size
    if n*p<=12:
        check=Counter()
        for a in product(rows,repeat=n):
            check[sig(a),sig(list(zip(*a)))]+=1
        assert t==check
    assert sum(t.values())==2**(n*p)
    return sorted(set(r for r,c in t)),sorted(set(c for r,c in t)),t

def mm(A,B):
    Bt=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col) if x and y) for col in Bt] for row in A]

def contraction(shape):
    V=prod(shape)
    m,n,p=shape
    d=verify_kernel(shape)
    # Nonnegative coefficients and the size of the whole unnormalized ensemble
    # bound every coefficient strictly by 2**bits. No wrap or carry occurs.
    bits=2*(m*n+n*p+m*p)+4
    dims=[]
    blocks=[]
    for i in range(3):
        a,b,c=shape[i],shape[(i+1)%3],shape[(i+2)%3]
        left,right,t=table(a,b)
        nxt,_,_=table(b,c)
        D=[[t[r,s] for s in right] for r in left]
        dims.append([len(left),len(right),len(t)])
        pair=[]
        for twist in (1,-1):
            J=[[1<<(bits*((V-sum(x*y for x,y in zip(r,s))+(1-twist)*r[-1]*s[-1])//2))
                for s in nxt] for r in right]
            pair.append(mm(D,J))
        blocks.append(pair)
    packed=0
    for X,Y,Z in product(*blocks):
        M=mm(mm(X,Y),Z)
        packed+=sum(x*y for r,s in zip(M,zip(*M)) for x,y in zip(r,s))
    hist={}
    den=1<<(2*(m+n+p)-1)
    for k in range(6*V+1):
        a=packed% (1<<bits)
        packed>>=bits
        assert a%den==0
        if a:hist[4*k]=a//den
    assert not packed and sum(hist.values())==1<<d
    assert hist[0]==hist[24*V]==2 and all(hist.get(24*V-k)==v for k,v in hist.items())
    if d<=19: assert direct(shape)==hist
    print(shape,d,dims,len(hist),list(hist.items())[:4],flush=True)
    return dict(half=shape,rank=d,matrices=dims,direct_checked=d<=19,histogram=hist)

if __name__=='__main__':
    tests=[(1,1,1),(1,2,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)]
    z=[contraction(s) for s in tests]
    sizes=list(product(range(1,5),repeat=3))+[(5,7,9),(4,5,10),(8,8,8)]
    ranks=[(s,verify_kernel(s)) for s in sizes]
    Path(__file__).with_suffix('.json').write_text(json.dumps(dict(columns=z,ranks=ranks),indent=1)+'\n')

