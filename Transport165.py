"""Exact certificates for shifted cube gates. Uses only Python integers and fractions."""
from fractions import Fraction
from collections import Counter, defaultdict
from itertools import product
from math import prod
from pathlib import Path
import json

from Gate165 import cube

corners = [(0,0),(1,0),(1,1),(0,1)]
edge_order = [(0,1),(1,2),(2,3),(3,0),(7,6),(6,5),(5,4),(4,7)] + [(i,7-i) for i in range(4)]


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length()-1
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
    return list(pivots.values())


def project_kernel(columns):
    """Output on a basis of the kernel of the constraints, column by column."""
    pivots, out = {}, []
    for lhs,rhs in columns:
        while lhs:
            k = lhs.bit_length()-1
            if k not in pivots:
                pivots[k] = (lhs,rhs)
                break
            a,b = pivots[k]
            lhs,rhs = lhs^a,rhs^b
        if not lhs:
            out.append(rhs)
    return out


def layer(w,h,k):
    for i,j in product(range(w//2), range(h//2)):
        yield [(2*i+k%2+dx)%w+w*((2*j+k%2+dy)%h) for dx,dy in corners]


def parity_at(state,face):
    return sum((state>>j)&1 for j in face)%2


def walsh_check(pbasis,g):
    """All characters on (p in P, c arbitrary). Only for a small open stack."""
    r = len(pbasis)
    assert r+g <= 16
    z = []
    for mask in range(1<<r):
        p = 0
        for i,b in enumerate(pbasis):
            if (mask>>i)&1:
                p ^= b
        z.extend((-1)**((p&c).bit_count()%2) for c in range(1<<g))
    stride = 1
    while stride<len(z):
        for i in range(0,len(z),2*stride):
            for j in range(i,i+stride):
                x,y = z[j],z[j+stride]
                z[j],z[j+stride] = x+y,x-y
        stride *= 2
    hist = Counter(z)
    assert sum(n for a,n in hist.items() if a)==4**r
    assert all(abs(a)==1<<g for a in hist if a)
    return dict(frequencies=len(z),raw_spectrum=dict(sorted(hist.items())))


def geometry(w,h,d,periodic,fix=False):
    assert w>=4 and h>=4 and w%2==h%2==0
    assert d>=2 and (not periodic or d>=4 and d%2==0)
    n,pixels = w*h//4,w*h
    g = d*n
    low = (1<<g)-1
    def vertex(z,x,y):
        return x%w+w*(y%h)+pixels*(z%d if periodic else z)
    def edge(a,b):
        return tuple(sorted((a,b)))
    def q(word):
        return ((word>>g)&word).bit_count()%2
    cols = {}
    rows = []
    for k in range(d):
        for j,face in enumerate(layer(w,h,k)):
            i = k*n+j
            nodes = [f+pixels*k for f in face] + [
                f+pixels*((k+1)%d if periodic else k+1) for f in reversed(face)]
            for e,(a,b) in enumerate(edge_order):
                pair = edge(nodes[a],nodes[b])
                assert pair not in cols
                pc = (1<<i if e>=8 else 0) | (1<<(g+i) if e in (3,7) else 0)
                cols[pair] = (i,pc)
                lhs = (1<<nodes[a])|(1<<nodes[b])
                if periodic and fix and k==0 and e>=8:
                    lhs |= 1<<(pixels*d)
                rows.append((lhs,pc))
            assert sum((cols[edge(nodes[e],nodes[(e+1)%4])][1]
                        for e in range(4))) == 1<<(g+i)
    assert len(cols)==12*g
    if periodic:
        assert len(cols)==3*pixels*d
    image = project_kernel(rows)
    pp = basis(x&low for x in image)
    r = (n-1)*(d if periodic else d-2) + int(periodic and not fix)
    assert len(pp)==r
    for word in image:
        weights = [((word>>(k*n))&((1<<n)-1)).bit_count()%2 for k in range(d)]
        assert len(set(weights))==1
        if not periodic:
            assert not word&((1<<n)-1)
            assert not (word>>((d-1)*n))&((1<<n)-1)
        if fix:
            assert not weights[0]
    pc_basis = basis(image)
    assert len(pc_basis)==r+g
    polar = basis(sum((q(a^b)^q(a)^q(b))<<j for j,b in enumerate(pc_basis)) for a in pc_basis)
    assert len(polar)==2*r
    walks = [(i,j) for i in range(w//2)
             for j in (range(h//2) if i%2==0 else reversed(range(h//2)))]
    witnesses = moves = 0
    for k in (range(d) if periodic else range(1,d-1)):
        for a,((i,j),(m,l)) in enumerate(zip(walks,walks[1:])):
            u = k*n+i*(h//2)+j
            v = k*n+m*(h//2)+l
            x,y = 2*max(i,m)+(k%2),2*max(j,l)+(k%2)
            dx,dy = int(i!=m),int(j!=l)
            nodes = [vertex(k,x-dx,y-dy),vertex(k,x,y),
                     vertex(k+1,x,y),vertex(k+1,x-dx,y-dy)]
            cross = 0
            owners = set()
            for t in range(4):
                owner,pc = cols[edge(nodes[t],nodes[(t+1)%4])]
                owners.add(owner)
                cross ^= pc
            assert len(owners)==4 and (cross&low)==(1<<u)|(1<<v)
            base = 1<<(u+g)
            assert q(base)^q(cross)^q(base^cross)==1
            witnesses += 1
            moves += int(a%2==0)
    assert moves==(n//2)*(d if periodic else d-2)
    info = dict(cross_section=[w,h],layers=d,periodic=periodic,
                fix_vertical_total=fix,vertices=pixels*(d+int(not periodic)),
                cubes=g,cycle_dimension=len(image),p_rank=r,pc_rank=len(pc_basis),
                polar_rank=len(polar),tree_plaquettes=witnesses,disjoint_target_pairs=moves)
    if g+r<=16:
        info.update(walsh_check(pp,g))
    return info


def interface(w,h):
    a,b = list(layer(w,h,0)),list(layer(w,h,1))
    n = len(a)
    columns = [sum((p in face)<<i for i,face in enumerate(a+b)) for p in range(w*h)]
    rank = len(basis(columns))
    assert rank==2*n-1
    out = dict(size=[w,h],blocks=n,rank=rank,bits_per_fiber=w*h-rank)
    if w*h<=16:
        counts = Counter(sum(parity_at(z,face)<<i for i,face in enumerate(a+b))
                         for z in range(1<<(w*h)))
        assert len(counts)==1<<rank
        assert all(k.bit_count()%2==0 and t==1<<(w*h-rank) for k,t in counts.items())
        out.update(distinct_pairs=len(counts),fiber_size=next(iter(counts.values())))
    return out


def integer_gates(p,b):
    assert 0<p<b
    def evaluate(g):
        return [sum(a*p**d*b**(12-d) for d,a in enumerate(poly)) for poly in g]
    W,B = evaluate(cube(1)),evaluate(cube(-1))
    x = Fraction(p,b)**4
    delta = (1-x)/(1+x)
    assert all(abs(v)<=delta*u for u,v in zip(W,B))
    # A single local bond toggle changes a port pair, on every nonzero input.
    for i,j in edge_order:
        for s,w in enumerate(W):
            assert p*w<=b*W[s^(1<<i)^(1<<j)]
    return W,B


def open_stack(p,b):
    """Contract 4x4, three alternating layers, fixing both outer masks to zero.
    Sum over every compatible pair of internal interface masks, no sampling.
    """
    W,B = integer_gates(p,b)
    A = list(layer(4,4,0))
    C = list(layer(4,4,1))
    groups = defaultdict(list)
    rev = [sum(((z>>j)&1)<<(7-j) for j in range(4)) for z in range(16)]
    def ports(z,plane):
        return tuple(sum(((z>>a)&1)<<j for j,a in enumerate(face)) for face in plane)
    for z in range(1<<16):
        a = ports(z,A)
        if any(m.bit_count()%2 for m in a):
            continue
        c = ports(z,C)
        flags = sum((m.bit_count()%2)<<j for j,m in enumerate(c))
        assert flags.bit_count()%2==0
        lo = prod(W[rev[m]] for m in a)
        hi = prod(W[m] for m in a)
        assert lo==hi
        groups[flags].append((c,lo))
    assert len(groups)==8 and all(len(g)==512 for g in groups.values())
    G = [B[m] if (m&15).bit_count()%2 else W[m] for m in range(256)]
    x = Fraction(p,b)**4
    delta = (1-x)/(1+x)
    eta = (1+x*delta**2)/(1+x)
    physical = extension = magnitudes = 0
    parts = []
    for flags,group in sorted(groups.items()):
        Z = T = U = 0
        up = [(tuple(rev[r] for r in c),w) for c,w in group]
        for (i,j,k,l),a in group:
            for (q,r,s,t),d in up:
                c0,c1,c2,c3 = i|q,j|r,k|s,l|t
                z = a*d
                Z += z*W[c0]*W[c1]*W[c2]*W[c3]
                term = z*G[c0]*G[c1]*G[c2]*G[c3]
                T += term
                U += abs(term)
        assert abs(T)<=U<=Z*delta**flags.bit_count()
        parts.append(dict(flags=flags,physical=Z,fixed_even=T,absolute=U))
        physical += Z
        extension += T
        magnitudes += U
    # Independent test with only the loss factors, for all choices of fixed middle flags.
    upper = [sum(row['physical']*delta**((s^row['flags']).bit_count()) for row in parts)
             for s in range(16)]
    assert all(v<=physical*eta**2 for v in upper)
    assert abs(extension)<=magnitudes<=max(upper)<physical
    return dict(t=f"{p}/{b}",shape=[4,4,3],denominator=f"{b}^144",
                internal_pairs=8*512**2,physical=physical,fixed_even=extension,
                absolute=magnitudes,absolute_ratio=float(Fraction(magnitudes,physical)),
                best_loss_bound=float(max(upper)/physical),all_phase_bound=str(eta**2),parts=parts)


def main():
    out = dict(interfaces=[interface(w,h) for w,h in [(4,4),(4,6),(6,8),(8,8)]],
               geometry=[geometry(4,4,d,False) for d in [2,3,4,5,6]]+
                        [geometry(w,h,d,True,b) for w,h,d in [(4,4,4),(4,6,6),(8,8,4)]
                         for b in (False,True)],
               contraction=open_stack(1,2))
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print(out["geometry"][1])
    print({k:v for k,v in out["contraction"].items() if k not in ["parts","physical","fixed_even","absolute"]})


if __name__=="__main__":
    main()
