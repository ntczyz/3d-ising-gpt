"""Independent enumeration of local half-edge pairings on touching squares."""
from itertools import product
from math import comb
from collections import defaultdict,Counter

def census(n):
    slots=defaultdict(list);edges=[]
    for i in range(n):
        q=[(i,i),(i+1,i),(i+1,i+1),(i,i+1)]
        for a,b in zip(q,q[1:]+q[:1]):
            slots[a].append(len(edges));slots[b].append(len(edges));edges.append((a,b))
    contacts=[v for v in slots.values() if len(v)==4]
    fixed=[tuple(v) for v in slots.values() if len(v)==2]
    hist=Counter()
    for state in product(range(3),repeat=len(contacts)):
        links=fixed[:]
        for es,d in zip(contacts,state):
            u,v=es[0],es[d+1]
            links.extend([(u,v),tuple(i for i in es if i not in (u,v))])
        uf=list(range(len(edges)))
        def root(i):
            while uf[i]!=i:i=uf[i]
            return i
        for u,v in links:uf[root(u)]=root(v)
        hist[len({root(i) for i in uf})]+=1
    assert hist=={k:comb(n-1,k-1)*2**(n-k) for k in range(1,n+1)}
if __name__=='__main__':
    for n in (2,4,6,8):census(n)
    print('half-edge circuit enumeration at 2,4,6,8 squares passed')
