"""Exact periodic incidence ranks for the alternating choice of expansion axes."""
from collections import defaultdict, Counter
from itertools import product
import json
from math import prod
from pathlib import Path
from Gate165 import cube, parity, pf_test
from Transport165 import basis, project_kernel


def boxes(side):
    for d in (0,1):
        yield from product(*(range(d,L,2) for L in side))


def axes(side, selected):
    origins = list(boxes(side))
    g = len(origins)
    assert len(selected)==g
    edges = defaultdict(list)
    for i,(x,axis) in enumerate(zip(origins, selected)):
        for b in product(range(2),repeat=3):
            v = tuple((j+k)%l for j,k,l in zip(x,b,side))
            edges[v].append((i,b[axis]))
    links = []
    parent = list(range(2*g))
    def root(t):
        while parent[t]!=t:
            parent[t] = parent[parent[t]]
            t = parent[t]
        return t
    for (u,a),(v,b) in edges.values():
        links.append(((1<<u) ^ (1<<v), (a<<u) ^ (b<<v)))
        parent[root(2*u+a)] = root(2*v+b)
    components = defaultdict(set)
    for w, ((u,a),_) in edges.items():
        components[root(2*u+a)].add(w)
    sectors = project_kernel(links)
    rank = len(basis(sectors))
    assert len(sectors)==prod(side)-g+1
    assert rank == g-len(components)+1
    assert min(map(len,components.values())) >= 4*min(side)
    return rank, components, sectors


def check(side):
    g = prod(side)//4
    uniform = []
    for i in range(3):
        r,c,_ = axes(side,[i]*g)
        assert len(c)==side[i]
        uniform.append(r)
    mixed = Counter()
    for i,j in product(range(3), repeat=2):
        if i==j:
            continue
        r,c,_ = axes(side, [i]*(g//2)+[j]*(g//2))
        assert len(c)==side[i]*side[j]//4
        mixed[r] += 1
    z = min(range(3),key=side.__getitem__)
    x,y = [i for i in range(3) if i!=z]
    r,c,flags = axes(side,[x]*(g//2)+[y]*(g//2))
    assert len(c)==prod(side)//(4*min(side))
    def label(w):
        return ((w[x]-1)%side[x]//2,w[y]//2)
    assert all(len(set(map(label,tube)))==1 for tube in c.values())
    ends = []
    for u in boxes(side):
        ends.append({label(tuple((v+k)%L for v,k,L in zip(u,b,side)))
                     for b in product(range(2),repeat=3)})
    assert all(len(e)==2 for e in ends)
    incidence = [sum((u in e)<<i for i,e in enumerate(ends))
                 for u in product(range(side[x]//2),range(side[y]//2))]
    assert len(basis(incidence))==g-r
    assert all((a&b).bit_count()%2==0 for a in flags for b in incidence)
    return dict(side=side, cubes=g, fixed_rank=uniform,
                mixed_rank_histogram=dict(sorted(mixed.items())), tube_axis='xyz'[z],
                tubes=len(c), points_per_tube=4*side[z], optimum_rank=r,
                saved_flags=min(uniform)-r)


def kernel_check():
    # The existing circular bottom and reversed top order, with the last
    # coordinate promoted to each chosen axis by cyclic rotation.
    corners = [(0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,1,1),(1,1,1),(1,0,1),(0,0,1)]
    W,B = cube(1),cube(-1)
    kernels = [[W[m] if parity(m)==s else B[m] for m in range(256)] for s in range(2)]
    assert all(not pf_test(g) for g in kernels)
    out = {}
    for i in range(3):
        order = [corners.index(tuple(b[(k-i+2)%3] for k in range(3))) for b in corners]
        for m in range(256):
            q = sum(((m>>j)&1)<<k for k,j in enumerate(order))
            assert parity(q)==sum((m>>k)&(1-b[i]) for k,b in enumerate(corners))%2
            assert kernels[parity(q)][q]==W[m]
        out['xyz'[i]]=order
    return out


if __name__ == '__main__':
    out = dict(port_orders=kernel_check(),tests=[check(s) for s in (
        (4,4,4),(4,6,4),(6,6,4),(6,6,6),(6,8,4),(8,8,8),(10,10,10),(8,12,6))])
    for row in out['tests']:
        print(row['side'],row['fixed_rank'],row['optimum_rank'],row['tubes'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')

