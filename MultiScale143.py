"""Construct the actual square-lattice all-odd witnesses used in the residue bounds."""
from collections import defaultdict
import json
from math import log1p
from pathlib import Path

DIRECTIONS=((-1,0),(1,0),(0,1),(0,-1))


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def edgeset(a,b):
    assert abs(a[0]-b[0])+abs(a[1]-b[1])==1
    return (a,b) if a<b else (b,a)


def quadrants(h,x,y):
    if not h:
        return set()
    half=1<<(h-1)
    edges=set()
    for dx,dy in ((0,0),(0,half),(half,0),(half,half)):
        edges.update(quadrants(h-1,x+dx,y+dy))
    a,b=x+half-1,y+half-1
    pts=[(a,b),(a+1,b),(a+1,b+1),(a,b+1)]
    edges.update(edgeset(p,q) for p,q in zip(pts,pts[1:]))
    return edges


def subdivide(p,q):
    d=(int(q[0]>p[0])-int(q[0]<p[0]),int(q[1]>p[1])-int(q[1]<p[1]))
    assert d in DIRECTIONS
    while p!=q:
        nxt=add(p,d)
        yield edgeset(p,nxt)
        p=nxt


def rooted(edges,root):
    adjacent=defaultdict(list)
    for x,y in edges:
        adjacent[x].append(y)
        adjacent[y].append(x)
    order=[root]
    parent={root:None}
    for p in order:
        for q in sorted(adjacent[p]):
            if q!=parent[p]:
                assert q not in parent
                order.append(q)
                parent[q]=p
    assert len(order)==len(edges)+1
    sizes=dict.fromkeys(order,1)
    for p in reversed(order[1:]):
        sizes[parent[p]]+=sizes[p]
    return adjacent,order,sum(log1p(s) for s in sizes.values())


def core(h):
    edges=quadrants(h,0,0)
    adjacent,_,cost=rooted(edges,(0,0))
    assert all(len(v)<=3 for v in adjacent.values())
    if h:
        q=(1<<h)-1
        assert [len(adjacent[p]) for p in ((0,0),(q,0),(q,q),(0,q))]==[1,2,2,1]
    expanded=set()
    for a,b in edges:
        expanded.update(subdivide((5*a[0],5*a[1]),(5*b[0],5*b[1])))
    return edges,expanded,cost


def complete(h):
    hubs,edges,_=core(h)
    neighbors,order,cost=rooted(edges,(0,0))
    tree=edges.copy()
    known=set(order)
    def attach(p,q):
        assert q not in known
        known.add(q)
        tree.add(edgeset(p,q))
    for x,y in order:
        if x%5==0 and y%5==0:
            need=3-len(neighbors[(x,y)])
            assert need>=0
            unused=[add((x,y),d) for d in DIRECTIONS if add((x,y),d) not in neighbors[(x,y)]]
            for q in unused[:need]:
                attach((x,y),q)
    for a,b in hubs:
        ex,ey=b[0]-a[0],b[1]-a[1]
        for i in (1,2,3,4):
            p=(5*a[0]+i*ex,5*a[1]+i*ey)
            sign=-1 if i==4 else 1
            attach(p,(p[0]-sign*ey,p[1]+sign*ex))
    adjacent,_,_=rooted(tree,(0,0))
    assert all(len(v) in (1,3) for v in adjacent.values())
    assert set(order)=={p for p,v in adjacent.items() if len(v)==3}
    return adjacent,order,cost


def audit(max_h=6):
    out=[]
    for h in range(max_h+1):
        adj,order,cost=complete(h)
        assert len(order)==5*(4**h)-4
        for b in sorted(set((1,max(1,len(order)//3),max(1,len(order)//2),len(order)))):
            retained=set(order[:b])
            selected={edgeset(p,q) for p in retained for q in adj[p]}
            vertices,_,_=rooted(selected,order[0])
            assert len(vertices)==2*(b+1)
            assert all(len(vertices[p])==(3 if p in retained else 1) for p in vertices)
        out.append(dict(h=h,quadrant_vertices=4**h,core_size=len(order),mean_log_cost=cost/len(order)))
    return out


if __name__=='__main__':
    results=audit()
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2)+'\n')
    print(results)
