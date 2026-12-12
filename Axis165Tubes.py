"""Contract checkerboard tubes in the port and spin bases, without truncation."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
import json
from Axis165Body import local_weights, planes
from Axis165 import kernel_check
from Gate165 import cube, parity

CORNERS = ((0,0,0),(1,0,0),(1,1,0),(0,1,0),
           (0,1,1),(1,1,1),(1,0,1),(0,0,1))
BLACK = [(0,0),(1,1)]
WHITE = [(0,1),(1,0)]


def kernels():
    W,B = [[sum(a*3**(12-d) for d,a in enumerate(row)) for row in cube(s)] for s in (1,-1)]
    ext = [[W[j] if parity(j)==s else B[j] for j in range(256)] for s in range(2)]
    order = kernel_check()
    out = {}
    for name in 'xy':
        out[name]=[]
        for j in range(256):
            mask = sum(((j>>v)&1)<<k for k,v in enumerate(order[name]))
            out[name].append(ext[parity(mask)][mask])
        assert out[name]==W
    return out


def tube(x,y):
    return ((x-1)%4//2,y%4//2)


def site(x,y):
    return (x-1)%2 + 2*(y%2)


def cube_masks(w,b,k):
    """w,b are site words of a single white/black tube in layers k and k+1."""
    low,high = [],[]
    for i,j in product(range(k,k+4,2),repeat=2):
        cells = [((i+x)%4,(j+y)%4,z) for x,y,z in CORNERS]
        if {tube(x,y) for x,y,_ in cells} != {w,b}:
            continue
        def mapped(t):
            return [sum(((q>>(site(x,y)+4*z))&1)<<a
                        for a,(x,y,z) in enumerate(cells) if tube(x,y)==t)
                    for q in range(256)]
        low.append(mapped(w))
        high.append(mapped(b))
    assert len(low)==2
    return low,high


def tables(spin=False):
    gates = kernels() if not spin else {a:[2**t for t in local_weights()] for a in 'xy'}
    out = {}
    for k,b in product(range(2),BLACK):
        w = next(t for t in WHITE if t[k]!=b[k])
        (u,v),(r,s)=cube_masks(w,b,k)
        g = gates['xy'[k]]
        out[b,k]=(WHITE.index(w),[[g[u[i]|r[j]]*g[v[i]|s[j]]
                                   for j in range(256)] for i in range(256)])
    return out


def pair(x,z,d):
    return (x>>(4*z)&15) + 16*(x>>(4*((z+1)%d))&15)


def small_sum(trans, stats=None):
    # Period two along z, counting its two parallel physical bonds separately.
    # B sees the next pair in reverse order.
    swap = [(q>>4)+16*(q&15) for q in range(256)]
    views = {}
    for b in BLACK:
        a,A=trans[b,0]
        c,C=trans[b,1]
        assert a!=c
        views[b]=(a,A,[[C[swap[i]][j] for j in swap] for i in range(256)])
    sectors = Counter()
    if stats is not None:
        lookup = []
        for b in BLACK:
            for k in range(2):
                i = trans[b,k][0]
                (f,g),_ = cube_masks(WHITE[i],b,k)
                lookup.append((i,[((f[v].bit_count()&1) + 2*(g[v].bit_count()&1))
                                  for v in (swap if k else range(256))]))
        for _,t,_ in views.values():
            for row in t:
                assert all(sum(bool(row[u + 16*v]) for v in range(16))==4 for u in range(16))
    total=0
    for x in product(range(256), repeat=2):
        term=1
        for a,A,C in views.values():
            term *= sum(u*v for u,v in zip(A[x[a]],C[x[1-a]]))
            if not term:
                break
        if stats is not None:
            pattern = sum(f[x[i]] << (2*j) for j,(i,f) in enumerate(lookup))
            ok = (pattern & 15).bit_count()%2==0 and (pattern>>4).bit_count()%2==0
            assert ok == bool(term)
            if ok:
                sectors[pattern] += 1
        total += term
    if stats is not None:
        assert len(sectors)==32 and set(sectors.values())=={1024}
        stats.update(sectors=len(sectors),per_sector=1024,white_survivors=sum(sectors.values()))
    return total


def independent_pair():
    degree=planes()
    acc=[1<<q for q in degree]
    for i in range(16):
        for v in range(65536):
            if not v>>i&1:
                w=v^(1<<i)
                a,b=acc[v],acc[w]
                acc[v],acc[w]=4*a+b,a+4*b
    return sum(z<<q for z,q in zip(acc,degree))


def trace_given(trans,white):
    import numpy as np
    values = []
    for b in BLACK:
        M = np.eye(16,dtype=object)
        for z in range(4):
            i,T = trans[b,z%2]
            a = pair(white[i],z,4)
            M = M @ np.array(T[a],dtype=object).reshape(16,16).T
        values.append(int(M.trace()))
    return prod(values)


def direct_given(white):
    """Original cubic-lattice bonds, one positive step per axis."""
    coords = list(product(range(4),repeat=3))
    edges = []
    for x in coords:
        for i in range(3):
            y = list(x)
            y[i] = (y[i]+1)%4
            edges.append((x,tuple(y)))
    def label(v):
        x,y,z=v
        return tube(x,y),site(x,y)+4*z
    constant = 0
    costs = [[],[]]
    for i,j in edges:
        (t,k),(u,h)=label(i),label(j)
        if t in WHITE and u in WHITE:
            constant += ((white[WHITE.index(t)]>>k)^(white[WHITE.index(u)]>>h))&1==0
        elif t in BLACK and u in BLACK:
            assert t==u
            costs[BLACK.index(t)].append((k,h,0))
        else:
            if t in WHITE:
                t,k,u,h=u,h,t,k
            costs[BLACK.index(t)].append((k,16,(white[WHITE.index(u)]>>h)&1))
    return (1<<constant)*prod(sum(1<<sum((((s>>k)^(s>>h)^v)&1)==0 for k,h,v in terms)
                                    for s in range(65536)) for terms in costs)


def main():
    pair_spin=independent_pair()
    stats = {}
    pair_ports=small_sum(tables(),stats)
    spin=tables(True)
    assert pair_ports == pair_spin<<64
    assert small_sum(spin)==pair_spin
    out=dict(pair_counts=stats,t='1/3',pair_shape=[4,4,2],pair_z_parallel=True,
             pair_spin_sum=pair_spin,pair_ports_num=pair_ports,pair_ports_denom=3**96,
             conditional_shape=[4,4,4],conditional=[])
    for w in [(0,0),(0xA5A5,0x3C17),(0xFF33,0x2198)]:
        z=trace_given(spin,w)
        assert z==direct_given(w)
        out['conditional'].append(dict(white_spin_words=w,spin_sum=z))
    print(out)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':
    main()


