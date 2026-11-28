"""Two source polynomials for the unit cube and a periodic four-cube packing."""
from collections import Counter
from itertools import product
from math import log1p,tanh

edges=[(i,i^d) for i in range(8) for d in (1,2,4) if not i&d]
counts=Counter()
for mask in range(1<<12):
    odd=0
    for k,(i,j) in enumerate(edges):
        if mask>>k&1:
            odd ^= (1<<i)|(1<<j)
    counts[odd,mask.bit_count()]+=1
def poly(odd):
    return [counts[odd,k] for k in range(13)]

# The bottom and top edges of an omitted xy face use the even-base cubes,
# its left and right edges use odd-base cubes.
def bases(x,y,z):
    return [(x,y-1,z),(x,y+1,z),(x-1,y,z-1),(x+1,y,z-1)]
def residue(v):
    return tuple(x%m for x,m in zip(v,(4,4,2)))
used=Counter(residue(p) for x,y,z in [(0,1,0),(2,3,0)] for p in bases(x,y,z))
expected={p for p in product(range(4),range(4),range(2)) if len({v%2 for v in p})==1}
assert set(used)==expected and all(v==1 for v in used.values())

if __name__=='__main__':
    print("even coefficients",poly(0),"adjacent source coefficients",poly(3))
    t=tanh(.221654626)
    corr=sum(a*t**k for k,a in enumerate(poly(3)))/sum(a*t**k for k,a in enumerate(poly(0)))
    print("cube correlation",corr,"increment per site",log1p(corr**4)/16)
