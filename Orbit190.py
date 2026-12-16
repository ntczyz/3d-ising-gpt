"""Zero-field nearest-neighbour Ising series on Z^n, computed in the dimension variable.
Division-free local spin identity. Signed permutations and translations of
active axes are quotient symmetries. New directions are counted in batches.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
from time import perf_counter
import sys

def dist(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))
def canon(A):
    if not A:return ()
    if len(A)==2:
        a,b=A
        v=tuple(sorted(abs(x-y) for x,y in zip(a,b) if x!=y))
        return ((0,)*len(v),v)
    # Only permutations of indistinguishable distance profiles need be tried.
    D={}
    for a in sorted(A):
        key=tuple(sorted(dist(a,b) for b in A))
        D.setdefault(key,[]).append(a)
    order=[D[k] for k in sorted(D,reverse=True)]
    num=1
    for g in order:num*=factorial(len(g))
    candidates=(product(*(permutations(row) for row in order)) if num<=72 else [order])
    best=None
    for rows in candidates:
        X=[p for g in rows for p in g]
        cols=[]
        for r in zip(*X):
            low=min(r)
            high=max(r)
            if low!=high:
                cols.append(min(tuple(v-low for v in r),tuple(high-v for v in r)))
        cols.sort()
        z=tuple(zip(*cols))
        if best is None or z<best:
            best=z
    return best

def cut(A):
    # Number of odd-coordinate cuts. Each incident edge toggles a unique cut.
    u=A[0]
    odd=set()
    for x in A:
        for j,(a,b) in enumerate(zip(u,x)):
            if b!=a:odd.symmetric_difference_update((j,h) for h in range(min(a,b),max(a,b)))
    return len(odd)

def viable(A,d):
    if not A:return d==0
    if len(A)>2*d:return False
    if len(A)==2:return dist(*A)<=d
    # Minimal T-join length is a minimum sum of pair distances.
    a=A[0]
    for j in range(1,len(A)):
        h=dist(a,A[j])
        if h<=d+1-len(A)//2 and viable(A[1:j]+A[j+1:],d-h):
            return True
    return False

def active_moves(A,budget):
    u=A[0]
    cols=list(zip(*A))
    # Each group of equal signed columns is invariant under permutations.
    G=[]
    for j,c in enumerate(cols):
        if j and c==cols[j-1]:G[-1].append(j)
        else:G.append([j])
    def walk(k,opts,w,extra):
        if k==len(G):
            yield opts,w,extra
            return
        g=G[k]
        j=g[0]
        below=sum(x<u[j] for x in cols[j])%2
        above=sum(x>u[j] for x in cols[j])%2
        m=len(g)
        for a in range(m+1):
            for b in range(m-a+1):
                for c in range(m-a-b+1):
                    cost=(a+c)*(1-below)+(b+c)*(1-above)
                    if cost>budget-extra:break
                    coef=comb(m,a)*comb(m-a,b)*comb(m-a-b,c)
                    step=tuple((i,-1) for i in g[:a])+tuple((i,1) for i in g[a:a+b])
                    step+=tuple((i,t) for i in g[a+b:a+b+c] for t in (-1,1))
                    yield from walk(k+1,opts+step,w*coef,extra+cost)
    yield from walk(0,(),1,0)

def transitions(A,k,dim):
    d=len(A[0])
    b=(k-cut(A))//2
    if b<0:return
    for moves,w,h in active_moves(A,b):
        rem=min(k-len(moves),b-h)
        for both in range(min(dim-d,rem//2)+1):
            for single in range(min(dim-d-both,rem-2*both)+1):
                cost=len(moves)+2*both+single
                if not cost:continue
                slots=both+single
                verts=[v+(0,)*slots for v in A]
                u=verts[0]
                B=set(verts[cost%2:])
                for j,r in moves:
                    v=u[:j]+(u[j]+r,)+u[j+1:]
                    if v in B:B.remove(v)
                    else:B.add(v)
                if len(B)+both*2+single>2*(k-cost):continue
                for j in range(d,d+slots):
                    for r in ((1,-1) if j<d+both else (1,)):
                        B.add(u[:j]+(r,)+u[j+1:])
                raw=tuple(sorted(B))
                if viable(raw,k-cost):
                    yield canon(raw),k-cost,both,single,w*(1 if cost%2 else -1)

def project(K,dim=None,verbose=False):
    assert K>=1 and K%2==1
    maxdim=(K+1)//2 if dim is None else dim
    zero=(0,)*maxdim
    unit=(1,)*maxdim
    edges=Counter()
    @lru_cache(maxsize=360000)
    def solve(A,k):
        if not A:return unit if k==0 else zero
        if k==0:return zero
        d=len(A[0])
        out=list(zero)
        for B,m,b,s,w in transitions(A,k,maxdim):
            row=solve(B,m)
            edges[k]+=1
            for n in range(d+b+s,maxdim+1):
                out[n-1]+=w*(2**s)*comb(n-d,b)*comb(n-d-b,s)*row[n-1]
        return tuple(out)
    rows=[]
    start=perf_counter()
    for k in range(1,K+1,2):
        row=solve(((0,),(1,)),k)
        dif=list(row)
        co=[]
        while dif:
            co.append(dif[0])
            dif=[b-a for a,b in zip(dif,dif[1:])]
        assert not any(co[(k+1)//2:])
        rec=dict(degree=k,values=row,newton=co[:(k+1)//2],calls=solve.cache_info().misses,
                 transitions=sum(edges.values()))
        rows.append(rec)
        if verbose:print(k,rec['newton'],rec['calls'],rec['transitions'],round(perf_counter()-start,3),flush=True)
    solve.cache_clear()
    return rows
if __name__=='__main__':
    project(int(sys.argv[1]) if len(sys.argv)>1 else 11,
            int(sys.argv[2]) if len(sys.argv)>2 else None,True)
