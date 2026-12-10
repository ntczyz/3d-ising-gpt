"""Count connected planar pair insertions through four horizontal edges."""
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import json

D = ((1,0),(-1,0),(0,1),(0,-1))
base = ((0,0),(1,0))
def dist(p,q):
    return abs(p[0]-q[0])+abs(p[1]-q[1])
def cost(p,q):
    a,b=p; c,d=q
    return min(dist(a,c)+dist(b,d),dist(a,d)+dist(b,c))
def edge(a,b):
    return tuple(sorted((a,b)))

@lru_cache(None)
def routes(a,b,maxlen):
    out=[]
    def visit(p,used,steps):
        if p==b:
            out.append(frozenset(steps));return
        for dx,dy in D:
            q=(p[0]+dx,p[1]+dy)
            if q not in used and len(steps)+1+dist(q,b)<=maxlen:
                visit(q,used|{q},steps+[edge(p,q)])
    visit(a,{a},[])
    return out

@lru_cache(None)
def corr(src):
    # With nonempty sources an even-graph denominator first matters above
    # order four. The square lattice has no cycles shorter than four.
    if not src:return (1,0,0,0,0)
    if len(src)==2:
        sets=routes(*src,4)
    else:
        a,*rest=src; sets=set()
        for b in rest:
            c,d=[v for v in rest if v!=b]
            if dist(a,b)+dist(c,d)>4:continue
            for p in routes(a,b,4-dist(c,d)):
                for q in routes(c,d,4-len(p)):
                    if p.isdisjoint(q):
                        sets.add(p|q)
    return tuple(sum(len(x)==j for x in sets) for j in range(5))

def coeff(p,q):
    g=corr(tuple(sorted(set(p)^set(q)))); a=corr(p); b=corr(q)
    return tuple(g[k]-sum(a[j]*b[k-j] for j in range(k+1)) for k in range(5))

def plane():
    sites=[(x,y) for x in range(-2,4) for y in range(-2,3)]
    basis=[p for p in combinations(sites,2) if cost(p,base)<=2]
    initial = [int(p==base) for p in basis]
    kernel=[[coeff(p,q) for q in basis] for p in basis]
    # [w^4] of (K-I)^j for each j. K-I has no constant part.
    def one(word):
        v=initial[:]
        for j in word:
            v=[sum(x*kernel[i][k][j] for i,x in enumerate(v) if x)
               for k in range(len(v))]
        return v[basis.index(base)]
    words=[(4,), (1,3),(3,1),(2,2), (1,1,2),(1,2,1),(2,1,1),(1,1,1,1)]
    pieces={','.join(map(str,w)):one(w) for w in words}
    by_count=[sum(pieces[','.join(map(str,w))] for w in words if len(w)==j)
              for j in range(1,5)]
    assert one((2,))==-1 and one((1,1))==6
    return dict(basis=basis,pieces=pieces,binomial_coeff=by_count,
                spans={n:(4*(n-1)+sum(v*comb(n+1,j) for j,v in enumerate(by_count,1)))
                       for n in range(1,13)})

if __name__=='__main__':
    data=plane()
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print(data['pieces'],data['binomial_coeff'],data['spans'])
