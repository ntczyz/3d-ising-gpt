"""Exact interface-cycle counting on open cubic boxes; no boundary wrapping."""
from collections import defaultdict
from itertools import combinations,product
from fractions import Fraction
from math import prod
import csv
from pathlib import Path

def step(p,d,delta=1):
    return tuple(x+(delta if i==d else 0) for i,x in enumerate(p))
def owner(method,p,d):
    v=step(p,d)
    if method=='axis-lines': return d,tuple(x for i,x in enumerate(p) if i!=d)
    if method=='horizontal-sheets-and-columns': return ('s',p[2]) if d<2 else ('c',p[:2])
    if method=='checkerboard-stars': return p if sum(p)%2==0 else v
    if method=='overlapping-cubes': return tuple(x-((x-p[d])%2) for x in p)
    if method=='edge-disjoint-squares':
        for i,j,pi,pj in [(0,1,0,0),(0,2,1,0),(1,2,1,1)]:
            if d not in (i,j) or p[d]%2!=(pi if d==i else pj): continue
            k=j if d==i else i
            return i,j,step(p,k,-((p[k]-(pj if k==j else pi))%2))
    if method=='111-layers': return sum(p)
    if method=='period-two-layer-pairs': return sum(p)//2
    if method=='aperiodic-layer-groups':
        # Thue-Morse controls the thickness (one or two diagonal bond layers).
        n=sum(p);i=0
        while n>=1+(i.bit_count()%2):
            n-=1+(i.bit_count()%2);i+=1
        return i
    if method=='open-2x2x2-bricks':
        key=lambda v:tuple(x//2 for x in v)
        return ('b',key(p)) if key(p)==key(v) else ('cut',p,d)
    if method=='comb-tree-and-chords':
        return 'tree' if d==0 or (d==1 and p[0]==0) or (d==2 and p[:2]==(0,0)) else (p,d)
    raise ValueError(method)
METHODS=['axis-lines','horizontal-sheets-and-columns','checkerboard-stars','overlapping-cubes',
         'edge-disjoint-squares','111-layers','period-two-layer-pairs','aperiodic-layer-groups',
         'open-2x2x2-bricks','comb-tree-and-chords']
def structure(n,method):
    sites=list(product(range(n),repeat=3))
    bonds=[(p,d) for p in sites for d in range(3) if p[d]+1<n]
    blocks=defaultdict(list)
    for e in bonds: blocks[owner(method,*e)].append(e)
    def rank(edges):
        parent={}
        def find(v):
            parent.setdefault(v,v)
            while v!=parent[v]:
                parent[v]=parent[parent[v]]
                v=parent[v]
            return v
        count=0
        for p,i in edges:
            u,v=find(p),find(step(p,i))
            if u==v: count+=1
            else: parent[u]=v
        return count
    dim=rank(bonds)-sum(rank(v) for v in blocks.values())
    cut=0
    for p in sites:
        for i,j in combinations(range(3),2):
            if max(p[i],p[j])+1>=n: continue
            es=[(p,i),(p,j),(step(p,i),j),(step(p,j),i)]
            cut+=len(set(owner(method,*e) for e in es))>1
    assert dim<=cut
    return bonds,blocks,dim,cut
def even_sum(edges):
    # Independent exact even-graph enumeration for the elementary cube.
    end=[(p,step(p,d)) for p,d in edges]
    value=0;t=Fraction(9,41)
    for mask in range(1<<len(end)):
        odd=set()
        for i,(p,q) in enumerate(end):
            if mask>>i&1: odd^={p,q}
        if not odd: value+=t**mask.bit_count()
    return value
if __name__=='__main__':
    rows=[]
    for method in METHODS:
        for n in (2,4,8,16):
            all_edges,blocks,d,cut=structure(n,method)
            if n==2:
                z=even_sum(all_edges)
                separate=prod(even_sum(es) for es in blocks.values())
                assert (1+Fraction(9,41)**4)**d<=z/separate<=2**d
            rows.append((method,n,d,cut))
    dest=Path(__file__).with_name('PartitionScale22.csv')
    with dest.open('w',newline='',encoding='utf-8') as f:
        out=csv.writer(f);out.writerow(['edge_partition','side','missing_cycle_dimension','split_unit_faces']);out.writerows(rows)
    print([r for r in rows if r[1]==16])

