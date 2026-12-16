"""Independent zero-distance check, cubic-lattice polygons and exact overlap counting.
Only input: nearest-neighbor edges of Z^3. Requires Python standard library.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json

O=(0,0,0)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def step(i,s):return tuple(s if j==i else 0 for j in range(3))
dirs=[step(i,s) for i in range(3) for s in (-1,1)]
def edge(x,y):return tuple(sorted((x,y)))
def vertices(edges):return {x for e in edges for x in e}
def shift(edges,p):
    return frozenset(edge(add(x,p),add(y,p)) for x,y in edges)
def canonical(edges):
    first=min(vertices(edges))
    return shift(edges,tuple(-s for s in first))

def polygons():
    """All unrooted undirected simple polygons up to translations.
    Start at lexicographic minimum, keep both orientations as a cross-check.
    """
    result={n:Counter() for n in (4,6,8,10)}
    path=[O]
    def visit(x):
        n=len(path)
        for d in dirs:
            y=add(x,d)
            if y==O:
                if n>=4:
                    poly=frozenset(edge(a,b) for a,b in zip(path,path[1:]+[O]))
                    assert len(poly)==n and len(vertices(poly))==n
                    result[n][poly]+=1
            elif y>O and y not in path and n+sum(map(abs,y))<=10:
                path.append(y)
                visit(y)
                path.pop()
    visit(O)
    assert all(v==2 for c in result.values() for v in c.values())
    return result

def contacts(squares,others):
    """One square fixed, include each translate of the other cycle meeting it once.
    Count edge-overlap failures. Among edge-disjoint pairs, correct the multiplicity
    of each union up to translation. Disjoint vertex sets need no correction.
    """
    collisions=Counter()
    unions=Counter()
    for A in squares:
        for B in others:
            offsets={tuple(a-b for a,b in zip(x,y)) for x in vertices(A) for y in vertices(B)}
            for p in offsets:
                C=shift(B,p)
                if A&C:
                    collisions[len(A&C)]+=1
                else:
                    unions[canonical(A|C)]+=1
    bymult=Counter(unions.values())
    return dict(shared_edges=dict(sorted(collisions.items())),
                edge_disjoint_union_multiplicity=dict(sorted(bymult.items())),
                # A set of m decompositions contributes once, not m times.
                correction=sum(collisions.values())+sum(m-1 for m in unions.values()))

def main():
    poly=polygons()
    counts={n:len(c) for n,c in poly.items()}
    pairs=contacts(poly[4],poly[6])
    # Square-square pairs, in the ordered product A4*A4.
    # Distinct squares can only share one edge or one vertex.
    pairs44=contacts(poly[4],poly[4])
    assert set(pairs44['edge_disjoint_union_multiplicity'])=={2}
    phi={2:Q(0),4:Q(counts[4]),6:Q(counts[6]),
         8:Q(counts[8])-Q(sum(pairs44['shared_edges'].values()),2),
         10:Q(counts[10]-pairs['correction'])}
    # u=t+(1-t^2)*phi'(t)/3 and c0=1-u^2
    u={j:Q(int(j==1))+((j+1)*phi[j+1]-(j-1)*phi.get(j-1,0))/3
       for j in range(1,10,2)}
    c0={k:-sum(x*u.get(k-j,0) for j,x in u.items()) for k in range(2,11,2)}
    assert all(x.denominator==1 for x in list(u.values())+list(c0.values()))
    data=dict(simple_cycles=counts,ordered44_shared_edges=pairs44['shared_edges'],
              pairs46=pairs,phi={j:str(x) for j,x in phi.items()},
              u={j:int(x) for j,x in u.items()},c0={k:int(x) for k,x in c0.items()})
    text=json.dumps(data,indent=2)+'\n'
    print(text,end='')
    dst=Path(__file__).with_suffix('.json')
    if dst.exists() and dst.read_bytes()!=text.encode('ascii'):
        raise SystemExit('Existing result differs')
    dst.write_bytes(text.encode('ascii'))
if __name__=='__main__': main()
