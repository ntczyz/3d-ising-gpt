"""Exact, strictly vertex-decreasing overlap recursion, with edge weights w=e^(-2K)."""
from fractions import Fraction
from functools import cache
from math import prod

def canonical(edges):
    weights={}
    for u,v,w in edges:
        if u==v: continue
        edge=min(u,v),max(u,v)
        weights[edge]=weights.get(edge,1)*w
    return tuple(sorted((u,v,w) for (u,v),w in weights.items()))

def merge(n,edges,i,j):
    assert i!=j
    verts=[x for x in range(n) if x!=j]
    loc={x:k for k,x in enumerate(verts)}
    loc[j]=loc[i]
    return canonical((loc[x],loc[y],w) for x,y,w in edges)

def induced(verts,edges):
    loc={x:k for k,x in enumerate(verts)}
    return canonical((loc[i],loc[j],w*w) for i,j,w in edges if i in loc and j in loc)

def separated(n,edges,i,j):
    mass=0
    for s in range(1<<n):
        if not s>>i&1 or s>>j&1: continue
        one=[v for v in range(n) if s>>v&1]
        two=[v for v in range(n) if not (s>>v&1)]
        cut=prod(w for a,b,w in edges if ((s>>a)^(s>>b))&1)
        mass+=cut*solve(len(one),induced(one,edges))*solve(len(two),induced(two,edges))
    return mass

@cache
def solve(n,edges):
    if not edges: return Fraction(1<<n)
    i,j,_=edges[0]
    a=solve(n-1,merge(n,edges,i,j))
    return a+separated(n,edges,i,j)/a

def exhaustive(n,edges,source=0):
    return sum((-1)**((s&source).bit_count())*prod(w for i,j,w in edges if ((s>>i)^(s>>j))&1)
               for s in range(1<<n))

if __name__=="__main__":
    cube=[(i,i^(1<<d)) for i in range(8) for d in range(3) if not (i>>d)&1]
    for weights in [(Fraction(16,25),),(Fraction(3,5),Fraction(2,3),Fraction(7,6))]:
        g=canonical((v,u,weights[h%len(weights)]) for h,(v,u) in enumerate(cube))
        z=solve(8,g)
        assert z==exhaustive(8,g)
        for i,j in [(0,1),(0,7)]:
            a=solve(7,merge(8,g,i,j))
            d=separated(8,g,i,j)
            c=(a*a-d)/(a*a+d)
            assert c==exhaustive(8,g,(1<<i)|(1<<j))/z
            print("weights",weights,"pair",(i,j),"exact",c)
