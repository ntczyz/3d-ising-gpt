"""Separate unrestricted single walks before and after one marked step."""
from Return181 import O,nbr,detours,root
from collections import defaultdict
from functools import lru_cache
import json
def clip(x,k):return tuple(max(-k,min(k,t)) for t in x)
@lru_cache(None)
def walk(x,n):
    if not n:return {x:1}
    a=defaultdict(int)
    for v,w in walk(x,n-1).items():
        for u in nbr(v,1):a[u]+=w
    return dict(a)

# Left inversion and right inversion via triangular series.
@lru_cache(None)
def right(x,n):
    if n==0:return 1
    return -sum(q*q*right(clip(y,1),n-i) for i in range(1,n+1)
                for y,q in walk(x,i).items())

@lru_cache(None)
def post(a,b,n):
    v=0
    for i in range(n+1):
        l,r=walk(a,i),walk(b,i)
        for u,p in l.items():
            q=r.get(u,0)
            if q:v+=p*q*right(clip(u,1),n-i)
    return v

@lru_cache(None)
def result(x,n):
    if n<2:return 0
    val=0
    for i in range(1,n):
        j=n-i-1
        t=walk(x,i)
        for a,p in t.items():
            val-=p*p*result(clip(a,2),n-i)
            for b,q in t.items():
                if a==b:continue
                B=nbr(b,1)
                A=nbr(a,1)
                for u in A:
                    for w in B:
                        if u!=w and (u in B or w in A):
                            val-=p*q*((u in B)+(w in A))*post(u,w,j)
                for u,v,w in detours(a):
                    if v==b:continue
                    for z in B:
                        if z!=u:
                            val+=p*q*(1 if z==w else 2)*post(w,z,j)
    return val

if __name__=='__main__':
    got=[result(O,m) for m in range(2,7)]
    print(got)
    direct=json.loads((root/'Return181.json').read_text())
    assert got==[2*(r['B']-r['next_N']) for r in direct[:len(got)]]
    (root/'Split181.json').write_text(json.dumps({'m':list(range(2,7)),'twice_net':got}))

