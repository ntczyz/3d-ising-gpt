"""Minimal sixteen-terminal witness on the index-seven lattice."""
from Four58 import nbr,retained,owner,dirs
from functools import cache
from itertools import combinations,product
from collections import Counter
owner=cache(owner)
def step(p,d,k=1):return tuple(x+k*y for x,y in zip(p,d))
def distance(p,q):return sum(abs(x-y) for x,y in zip(p,q))
def sides(z,k):
    found={}
    for first in nbr(z):
        for axis in dirs if k>1 else dirs[:1]:
            cores=[step(first,axis,i) for i in range(k)]
            if z in cores or any(map(retained,cores)):continue
            choices=[]
            for c in cores:
                used=[s for s in nbr(c) if s in cores or s==z and c==first]
                choices.append(list(combinations([s for s in nbr(c) if s not in cores and s!=z and not retained(s)],3-len(used))))
            for leaves in product(*choices):
                pts=cores+[v for row in leaves for v in row]
                labs=frozenset(map(owner,pts))
                if len(labs)==2*k+1:
                    found.setdefault(labs,(cores,leaves))
    return found
def candidates():
    z=(1,0,0)
    for k in (1,2,3):
        for u,us in sides(z,k).items():
            for v,vs in sides(z,7-k).items():
                if u.isdisjoint(v):
                    yield z,us,vs,sorted(u|v)
if __name__=='__main__':
    print('candidate count',sum(1 for _ in candidates()))
