"""Coefficient extraction from a synchronized finite automaton.
Three displacement counters. A local marked transition is a constant plus
a table of point corrections (equivalently three extra prefix counters).
All terms allow earlier meetings. Two inverse series remove them later.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import sys

root = Path(__file__).resolve().parent
O = (0,0,0)
axes = tuple(a for a in product((-1,0,1),repeat=3) if sum(map(abs,a))==1)

def add(a,b):
    return (a[0]+b[0],a[1]+b[1],a[2]+b[2])

def sub(a,b):
    return (a[0]-b[0],a[1]-b[1],a[2]-b[2])

def norm(x):
    return abs(x[0])+abs(x[1])+abs(x[2])

def clip(x,k):
    return tuple(max(-k,min(k,r)) for r in x)

@lru_cache(None)
def walk(x,d=1):
    return tuple(a for a in axes if add(x,a)<O and norm(add(x,a))==norm(x)+d)

@lru_cache(None)
def plain(x,y,t):
    return tuple((clip(add(x,i),t),clip(add(y,l),t),sub(i,l))
                 for i in walk(x) for l in walk(y))

@lru_cache(None)
def triples(x):
    opt=[]
    for i in walk(x):
        u = add(x,i)
        for b in walk(u,-1):
            v = add(u,b)
            if v==x:continue
            for k in walk(v):
                w=add(v,k)
                if w!=u:opt.append((i,sub(v,x),sub(w,x),clip(w,1)))
    return tuple(opt)

@lru_cache(None)
def marked(x,y):
    # Entries are (result state, displacement, generic mass, exceptions).
    # A 7-variable diagonal checks one of finitely many prescribed offsets.
    for_a = defaultdict(Counter)
    baseline = Counter()
    for l in walk(y):
        t = clip(add(y,l),1)
        for i,v,w,s in triples(x):
            key = (s,t,sub(w,l))
            baseline[key]+=2
            for lag in {O,sub(O,v),sub(l,i),sub(l,w)}:
                bad = lag==O or add(lag,v)==O or add(lag,i)==l
                mass = 0 if bad else (1 if add(lag,w)==l else 2)
                for_a[key][lag]+=mass-2
        for i in walk(x):
            key = (clip(add(x,i),1),t,sub(i,l))
            for e in axes:
                for lag in (sub(e,i),sub(l,e)):
                    if lag!=O and add(lag,i)!=l:
                        for_a[key][lag]-=1
    return tuple((s,t,a,baseline[s,t,a],for_a[s,t,a])
                 for s,t,a in set(for_a)|set(baseline))

def append(cur,nxt,d,k,u):
    for (x,y,lag),p in cur.items():
        for s,t,a in plain(x,y,k):
            r=add(lag,a)
            if norm(r)<=2*d+u:
                nxt[s,t,r]+=p

def coeff(cur):
    v=Counter()
    for (x,y,r),p in cur.items():
        if r==O:
            assert x==y
            v[x]+=p
    return v

def row(start,M,k):
    before={(start,start,O):1}
    after={}
    b=[coeff(before)]
    X=[Counter()]
    for h in range(1,M+1):
        a=Counter()
        c=Counter()
        append(before,a,M-h,k,2 if k==2 else 0)
        if k==2:
            append(after,c,M-h,1,0)
            for (x,y,lag),p in before.items():
                if lag==O:continue
                for s,t,shift,bg,exc in marked(x,y):
                    r=add(lag,shift)
                    if norm(r)<=2*(M-h):
                        mul=bg+exc[lag]
                        if mul:c[s,t,r]+=p*mul
        before,after=a,c
        b.append(coeff(before))
        X.append(coeff(after))
    return b,X

def calc(n):
    # A left row of B_2^{-1} is solved on demand in ascending powers.
    left=[Counter() for _ in range(n+1)]
    right=[Counter() for _ in range(n+1)]
    left[0][O]=1
    X0=[0]*(n+1)
    table2={}
    table1={}
    for j in range(n+1):
        for x,p in left[j].items():
            if not p:continue
            if x not in table2:table2[x]=row(x,n-j,2)
            B,X=table2[x]
            for h in range(1,n-j+1):
                for t,c in B[h].items():left[j+h][t]-=p*c
                for t,c in X[h].items():right[j+h][t]+=p*c
                if not j:X0[h]=sum(X[h].values())
    mid=[sum(v.values()) for v in right]
    # Right multiplication by B_1^{-1} through Y B_1 = B_2^{-1} X.
    for j in range(n+1):
        for x,p in right[j].items():
            if not p:continue
            if x not in table1:table1[x]=row(x,n-j,1)[0]
            for h in range(1,n-j+1):
                for t,c in table1[x][h].items():right[j+h][t]-=p*c
    twice=[sum(v.values()) for v in right]
    assert all(c%2==0 for c in twice)
    return dict(unrestricted=X0,after_left=mid,after_both=twice,A=[v//2 for v in twice])

if __name__=='__main__':
    assert __debug__
    n=int(sys.argv[1]) if len(sys.argv)>1 else 6
    d=calc(n)
    print(d,flush=True)
    assert d['A'][:min(7,n+1)]==[0,0,3,67,1134,13732,143082][:min(7,n+1)]
    alt=root/'Bulk184.json'
    if alt.exists():
        for rec in json.loads(alt.read_text(encoding='utf8'))['rows']:
            if rec['m']<=n: assert d['A'][rec['m']]==rec['A']
    (root/'Diagonal184.json').write_text(json.dumps(d,indent=2)+'\n',encoding='utf-8')

