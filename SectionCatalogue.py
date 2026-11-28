"""Exact HNF classification of straight no-skipping cuts at fixed layer size."""
from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod
from collections import Counter

def hnfs(n):
    return [(a,b,n//a) for a in range(1,n+1) if n%a==0 for b in range(a)]

def belongs(p,h):
    x,y=p
    a,b,c=h
    return y%c==0 and (x-b*(y//c))%a==0

def embed(k,x,y):
    if k==1:
        return (0,x,y)
    if k==2:
        return (x,-x,y)
    return (x,y,-x-y)

def coord(k,p):
    return (p[1],p[2]) if k==1 else ((p[0],p[2]) if k==2 else p[:2])

def orbit(k,h,possible):
    a,b,c=h
    v=embed(k,a,0)
    w=embed(k,b,c)
    normal=tuple(int(i<k) for i in range(3))
    images=set()
    for order in permutations(range(3)):
        for signs in product((-1,1),repeat=3):
            def transform(p): return tuple(s*p[i] for s,i in zip(signs,order))
            if transform(normal) not in (normal,tuple(-z for z in normal)):
                continue
            u1,u2=coord(k,transform(v)),coord(k,transform(w))
            hits=[g for g in possible if belongs(u1,g) and belongs(u2,g)]
            assert len(hits)==1  # containment between lattices of the same index
            images.add(hits[0])
    return images

def metric(k,h):
    limit=sum(map(abs,embed(k,h[0],0)))
    lengths=Counter()
    for x,y in product(range(-limit,limit+1),repeat=2):
        if (x,y)==(0,0) or not belongs((x,y),h):
            continue
        p=embed(k,x,y)
        d=sum(map(abs,p))
        if d<=limit:
            lengths[d]+=factorial(d)//prod(factorial(abs(i)) for i in p)
    d=min(lengths)
    return d,Fraction(lengths[d],2*d)

if __name__=='__main__':
    n=16
    options=hnfs(n)
    for k in range(1,4):
        left=set(options)
        rows=[]
        while left:
            h=min(left)
            group=orbit(k,h,options)
            left-=group
            d,count=metric(k,h)
            assert all(metric(k,p)==(d,count) for p in group)
            rows.append((h,len(group),d,count))
        best=max(d for h,num,d,count in rows)
        print(k,'HNF',len(options),'orbits',len(rows),'max distance',best)
        print('shortest winding count/site for max distance:',
              [(h,str(v)) for h,num,d,v in rows if d==best])
