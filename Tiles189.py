"""Classify the transverse support of one cut crossed four times.
The left side contains source sites p,q. The right contacts a,b
may be equal, distinct or absent for a terminal cut.
"""
from collections import Counter,defaultdict
from itertools import product,permutations
from functools import lru_cache

def chains(k):
    if k==0:
        yield ()
        return
    for old in chains(k-1):
        for x in range(max(old,default=-1)+2):yield old+(x,)

def select(word):
    c=Counter(word)
    odd=tuple(x for x in c if c[x]%2)
    if not odd:return [(x,x) for x in c]
    return [odd] if len(odd)==2 else []

def canon(u,v,p,q):
    li=max(u)+1
    lo=max(v)+1
    def reps(n,ends):
        for ix in permutations(range(n)):
            if not ends or tuple(sorted(ix[a] for a in ends))==(0,int(ends[0]!=ends[1])):
                yield ix
    edges=min(tuple(sorted((l[i],li+r[j]) for i,j in zip(u,v)))
       for l,r in product(reps(li,p),reps(lo,q)))
    return (li,lo,int(p[0]!=p[1]),int(q[0]!=q[1]) if q else -1,edges)

@lru_cache(None)
def tiles(terminal):
    out=set()
    for u,v in product(chains(4),repeat=2):
        li=max(u)+1
        lo=max(v)+1
        if li+lo>(5 if terminal else 6):continue
        # Two consecutive diamond shells have no 4-cycle.
        if li==lo==2 and len(set(zip(u,v)))==4:continue
        for p,q in product(select(u),([()] if all(i%2==0 for i in Counter(v).values())
                                             else []) if terminal else select(v)):
            tile=canon(u,v,p,q)
            _,_,_,cross,E=tile
            edges=E+(((li,li+1),) if cross==1 else ())
            seen={0}
            for _ in range(li+lo):
                for i,j in edges:
                    if i in seen or j in seen:seen.update((i,j))
            if len(seen)==li+lo:out.add(tile)
    return sorted(out)

def sites(r):
    return sorted({(x,sign*(r-abs(x))) for x in range(-r,r+1) for sign in (-1,1)})
def adj(p,r):
    x,y=p
    return tuple(a for a in ((x+1,y),(x-1,y),(x,y+1),(x,y-1))
                 if abs(a[0])+abs(a[1])==r)
@lru_cache(None)
def outward(p):
    return adj(p,abs(p[0])+abs(p[1])+1)

def key(p,q):
    return (p,q) if p<=q else (q,p)

@lru_cache(None)
def placements(r,tile):
    li,lo,ab,cd,E=tile
    # Work separately inside each connected component. The possible
    # disconnected pieces communicate only through the right pair.
    sites_by_type=(sites(r-1),sites(r))
    neigh=[set() for _ in range(li+lo)]
    for i,j in E:
        neigh[i].add(j)
        neigh[j].add(i)
    assignment={}
    seen=set()
    counts=Counter()
    def run():
        if len(assignment)==li+lo:
            left=key(assignment[0],assignment[ab])
            right=key(assignment[li],assignment[li+cd]) if cd>=0 else ()
            flags=(left,right,tuple(sorted((assignment[i],assignment[j]) for i,j in E)))
            if flags not in seen:
                seen.add(flags)
                counts[left,right]+=1
            return
        i=max((u for u in range(li+lo) if u not in assignment),
               key=lambda u:(len(neigh[u]&assignment.keys()),len(neigh[u])))
        linked=neigh[i]&assignment.keys()
        s=int(i>=li)
        candidates=sites_by_type[s] if not linked else adj(assignment[next(iter(linked))],r-1+s)
        for pt in candidates:
            if pt not in assignment.values() and all(
                  abs(assignment[j][0]-pt[0])+abs(assignment[j][1]-pt[1])==1 for j in linked):
                assignment[i]=pt
                run()
                del assignment[i]
    run()
    return counts
def name(tile):
    li,lo,ab,cd,E=tile
    return f'{li}{lo}.'+str(ab)+('T' if cd<0 else str(cd))+'.'+''.join(
          str(i)+str(j-li) for i,j in E)
if __name__=='__main__':
    for terminal in (True,False):
        print('Terminal',terminal)
        for t in tiles(terminal):
            print(name(t),[sum(placements(r,t).values()) for r in (1,2,3,4)])
