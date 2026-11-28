"""Shell excess one: support inversion and independent truncated transfer."""
from collections import Counter
from functools import cache
from itertools import combinations
from fractions import Fraction as Q
from Local46 import transfer

root=(0,0)
def neighbors(p):
    x,y=p
    return {(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
def radius(p):
    return sum(map(abs,p))
def supports(d):
    layer={frozenset({root})}
    for size in range(2,d+3):
        layer={s|{v} for s in layer for p in s for v in neighbors(p)-s if radius(v)<=d}
        if size>=d+1:
            yield from (s for s in layer if max(map(radius,s))==d)
def kind(s,d):
    if len(s)==d+1: return 'path repetition'
    edges=sum(len(neighbors(p)&s) for p in s)//2
    return 'square' if edges==len(s) else 'tree'
def canonical(s):
    return min(tuple(sorted((i*x,j*y) if b else (j*y,i*x) for x,y in s))
               for i in (-1,1) for j in (-1,1) for b in (0,1))
def shell(d,r):
    k=d+1
    @cache
    def raw(s):
        sites=[root]+[p for p in s if p!=root]
        return transfer(sites,r,k)[0][1][k]
    total=Counter()
    for s in supports(d):
        others=s-{root}
        weight=sum((-1)**(len(others)-m)*raw(canonical({root,*u}))
                   for m in range(len(others)+1) for u in combinations(others,m))
        total[kind(s,d)]+=weight
    return total
def direct(d,r,k):
    sites=[root]+[(x,y) for x in range(-d,d+1) for y in range(-d,d+1) if 0<abs(x)+abs(y)<=d]
    bonds=[(1<<i)|(1<<j) for i,j in combinations(range(len(sites)),2) if sites[i] in neighbors(sites[j])]
    return graph_coeff(len(sites),bonds,r,k)

def graph_coeff(n,bonds,r,k):
    masks=sorted(sum(1<<i for i in u) for m in range(k+2) for u in combinations(range(n),m))
    f={(0,j):int(j==0) for j in range(k+1)}
    lam=[Q(1)]
    for j in range(k+1):
        if j:
            lam.append(sum(f[u,j-u.bit_count()] for u in masks if 0<u.bit_count()<=j))
        for s in masks[1:]:
            if s.bit_count()+j>k+1: continue
            v=r**(4*s.bit_count()-2*sum(s&e==e for e in bonds))
            rhs=sum(f[u,j-(u&~s).bit_count()] for u in masks if u!=s and (u&~s).bit_count()<=j)
            f[s,j]=(v*rhs-sum(lam[i]*f[s,j-i] for i in range(1,j+1)))/(1-v)
    return f[1,k]
if __name__=='__main__':
    for d in range(1,7):
        counts=Counter(kind(s,d) for s in supports(d))
        assert counts['square']==(d-1)*2**d
        print(d,counts)
    for r in (Q(1,2),Q(25,39)):
        vals=shell(2,r)
        assert sum(vals.values())==direct(2,r,3)-direct(1,r,3)
        print(str(r),{s:float(v) for s,v in vals.items()},float(sum(vals.values())))

        edges=[3,6,12,9] # bits of the two endpoints on a cyclically ordered square
        weights={}
        for mask in range(16):
            value=graph_coeff(4,[e for i,e in enumerate(edges) if mask>>i&1],r,3)
            weights[mask]=value-sum(w for u,w in weights.items() if u&mask==u)
        trees=sum(w for u,w in weights.items() if u.bit_count()==3)
        loop=weights[15]
        assert 4*(trees+loop)==vals['square']
        h=r*r
        assert loop>=h**10*(1/h-1)**4>0
        print('one square spanning trees / full loop',float(trees),float(loop))
