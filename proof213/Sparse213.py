"""Sparse tensor contraction for high-field Ising coefficients on a 3D torus.

Python >=3.10. Step directions retain all bonds even for a period of two.
The optional sources are marked by a separate parity bit, never a signed
base-Q digit. This is a demonstrator of the recursion, not a fast estimator.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
import json

def shift(v, i, dx, side):
    return v[:i] + ((v[i]+dx) % side,) + v[i+1:]


class Tower:
    def __init__(self, side, b, n, leaf, sources=()):
        if not (side >= 2 and b >= 2 and side % b == 0 and n > 0 and leaf >= 1):
            raise ValueError("Require b | side, b >= 2, n and leaf positive")
        self.side, self.b, self.n, self.leaf = side, b, n, leaf
        self.vertices = frozenset(product(range(side), repeat=3))
        self.sources = frozenset(sources)
        assert self.sources <= self.vertices
        self.B = 3*n+1
        self.width = (len(self.vertices)+1).bit_length()*n+1
        self.Q = 1 << self.width
        self.mask = (1 << (self.width*self.B*(n+1)))-1
        self.empty = (0,)*(3*b+1)
        self.nb = {v: [(shift(v, i, dx, side), dx) for i in range(3) for dx in (-1, 1)]
                   for v in self.vertices}
        self.tag = {v: tuple(int(v[i] % b == t) for i in range(3) for t in range(b))
                    + (int(v in self.sources),) for v in self.vertices}
        self.stats = Counter()

    def combine(self, a, b):
        t = tuple(x+y for x,y in zip(a[:-1], b[:-1]))
        return t + (a[-1] ^ b[-1],)

    def profile(self, A):
        c = self.empty
        for v in A:
            c = self.combine(c, self.tag[v])
        return c

    def fold(self, left, right, budget):
        out = defaultdict(int)
        for h, val in left.items():
            k = sum(h[:self.b])
            for z, val2 in right.items():
                if k+sum(z[:self.b]) <= budget:
                    # Multiplication is in the quotient of Z by a power of two.
                    out[self.combine(h,z)] += val * val2 & self.mask
        return {h: c & self.mask for h,c in out.items() if c & self.mask}

    def charge(self, S, A, outside, fixed):
        # Vertices of S, arcs within S and arcs crossing into the already fixed part.
        live = fixed | A
        out = sum((w in S or w in outside) and w not in live
                  for v in A for w,dx in self.nb[v] if dx == 1)
        out += sum(w in fixed for v in S-A for w,dx in self.nb[v] if dx == -1)
        return self.B*len(A)+out

    def strips(self, V, fixed, budget, axis):
        # A true sweep. Forget a spin immediately after its last incident edge.
        outside = self.vertices-V
        states = {(frozenset(),self.empty):1}
        order = sorted(V, key=lambda p:(p[axis],p))
        pos = {p:i for i,p in enumerate(order)}
        last = {p:max([pos[p]] + [pos[w] for w,_ in self.nb[p] if w in V]) for p in V}
        for i,v in enumerate(order):
            earlier = [(w,dx) for w,dx in self.nb[v] if w in outside or pos[w]<i]
            new = defaultdict(int)
            for (live,h), c in states.items():
                for a in range(1+int(sum(h[:self.b])<budget)):
                    d = sum((a and w not in live and w not in fixed) if dx==1
                            else (not a and (w in live or w in fixed)) for w,dx in earlier)
                    fresh = live | {v} if a else live
                    key = (frozenset(w for w in fresh if last[w]>i),
                           self.combine(h,self.tag[v]) if a else h)
                    new[key] += (c << (self.width*(self.B*a+d))) & self.mask
            states = {t:v0 & self.mask for t,v0 in new.items() if v0 & self.mask}
            self.stats["max_frontier_states"] = max(self.stats["max_frontier_states"], len(states))
        assert all(not live for live,h in states)
        self.stats["leaf"] += 1
        return {h:c for (_,h),c in states.items()}

    def fixed_cut(self, V, fixed, budget, S, boxes, cap, accept, reject=None):
        result = defaultdict(int)
        outside = self.vertices-V
        for k in range(min(cap, budget, len(S))+1):
            for combi in combinations(sorted(S), k):
                A = frozenset(combi)
                ha = self.profile(A)
                if reject is not None and reject(ha):
                    continue
                self.stats["seam_assignments"] += 1
                d = self.charge(S, A, outside, fixed)
                table = {ha:(1 << (self.width*d)) & self.mask}
                for cell in boxes:
                    # No edges between different cells. The complement is
                    # relevant only through negative spins adjacent to the cell.
                    child = self.box(cell, fixed | A, budget-k)
                    table = self.fold(table,child,budget)
                for h,val in table.items():
                    if accept(h):
                        result[h] += val
        return dict(result)

    def box(self, V, fixed, budget):
        if not V:
            return {self.empty:1}
        if budget==0:
            d = sum(w in fixed for v in V for w,dx in self.nb[v] if dx == -1)
            return {self.empty:(1 << (self.width*d)) & self.mask}
        # Residues determine full local plane counts in a cell of the first grid.
        values = [sorted({v[i] for v in V}) for i in range(3)]
        assert all(len({x%self.b for x in xs})==len(xs) for xs in values)
        axis = max(range(3),key=lambda i:len(values[i]))
        xs = values[axis]
        w = len(xs)
        if w <= self.leaf:
            return self.strips(V,fixed,budget,axis)
        self.stats["adaptive"] += 1
        mid = xs[w//3:w-w//3]
        out = defaultdict(int)
        # Cell coordinates are shifted before entering this routine, hence
        # sorted actual coordinates give the correct linear order.
        for c in mid:
            S = frozenset(v for v in V if v[axis]==c)
            cells = [frozenset(v for v in V if v[axis]<c),frozenset(v for v in V if v[axis]>c)]
            def accept(h):
                return c==min(mid,key=lambda x:h[axis*self.b+x%self.b])
            batch = self.fixed_cut(V,fixed,budget,S,cells,budget//len(mid),accept)
            for h,val in batch.items():
                out[h]+=val
        return dict(out)

    def contract(self):
        b,n,L = self.b,self.n,self.side
        # Work in the coordinates translated by the selected grid offsets.
        # Sources translate too. The lexicographically first minimum is
        # tested in the original coordinates.
        V = self.vertices
        S = frozenset(v for v in V if any(x%b==0 for x in v))
        cells = defaultdict(set)
        for v in V-S:
            cells[tuple(x//b for x in v)].add(v)
        boxes = list(map(frozenset,cells.values()))
        assert all(all(w in S or w in cell for v in cell for w,dx in self.nb[v]) for cell in boxes)
        def reject(h):
            return any(b*h[i*b] > n for i in range(3))
        def owner(h,offset):
            return all(offset[i]==min(range(b),key=lambda j:h[i*b+(j-offset[i])%b])
                       for i in range(3))
        values = [0,0]
        offsets = list(product(range(b),repeat=3))
        # At zero sources all shifted contraction tables coincide.
        for off in offsets if self.sources else [offsets[0]]:
            if self.sources:
                moved = {tuple((v[i]-off[i])%L for i in range(3)) for v in self.sources}
                self.tag = {v:t[:-1]+(int(v in moved),) for v,t in self.tag.items()}
            batch = self.fixed_cut(V, frozenset(), n, S, boxes, 3*(n//b),
                    lambda h: self.sources and owner(h,off) or not self.sources, reject)
            for h,c in batch.items():
                mult = 1 if self.sources else sum(owner(h,z) for z in offsets)
                values[h[-1]] += mult*c
        return [v & self.mask for v in values]

    def unpack(self, values):
        result = {}
        for k in range(self.n+1):
            for j in range(self.B):
                a = tuple((v >> (self.width*(k*self.B+j))) & (self.Q-1) for v in values)
                if any(a):
                    assert j<=3*k
                    result[k,j]=a
            assert sum(sum(v) for (i,_),v in result.items() if k==i)==comb(len(self.vertices),k)
        return result

def direct(L,n,sources):
    # Independent counts from the full cut size in the unshifted graph.
    vertices = list(product(range(L),repeat=3))
    arcs = [(v,shift(v,i,1,L)) for v in vertices for i in range(3)]
    out=defaultdict(lambda:[0,0])
    for k in range(n+1):
        for U in combinations(vertices,k):
            D=set(U)
            boundary=sum((a in D)!=(b in D) for a,b in arcs)
            assert boundary%2==0
            out[k,boundary//2][len(D.intersection(sources))%2] += 1
    return {p:tuple(v) for p,v in out.items()}


def multiply(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                out[i+j]+=x*y
    return out


def moments(table,L,n):
    # Return k [y^k] log W(y,x) / L^3 as polynomials in ascending powers of x.
    c = [[sum(table.get((k,j),(0,0))) for j in range(3*k+1)] for k in range(n+1)]
    v = [[0]]
    for k in range(1,n+1):
        t = [k*a for a in c[k]]
        for i in range(1,k):
            t=[a-b for a,b in zip(t,multiply(c[i],v[k-i]),strict=True)]
        v.append(t)
    return [[Fraction(a,L**3) for a in p] for p in v]


def high_field(L,b,n,leaf):
    if L<=n:
        raise ValueError("Need a period longer than the requested prefix")
    T=Tower(L,b,n,leaf)
    return moments(T.unpack(T.contract()),L,n)


def reduced_pressure(mu):
    # The output is F_{n+1} of round 202, plus a uniform two-sided error interval.
    n = len(mu)-1
    p = [Fraction(0)]*(3*n+1)
    for k in range(1,n+1):
        w=Fraction((n+1-k)*(n+2-k),k*(n+1)*(n+2))
        for j,a in enumerate(mu[k]):
            p[j]+=w*a
    r=(Fraction(1,n+1)+Fraction(1,n+2))/2
    return p,(-3*r/2,r)


def check(L,b,n,leaf,source,ref):
    T=Tower(L,b,n,leaf,source)
    z=T.contract()
    hist=T.unpack(z)
    oracle=direct(L,n,source)
    assert hist==oracle,[(k,hist.get(k),oracle.get(k)) for k in set(hist)|set(oracle)
                         if hist.get(k)!=oracle.get(k)][:3]
    mu=moments(hist,L,n)
    upto=min(L-1,n,len(ref))
    for k in range(1,upto+1):
        expected=[0]*(3*k+1-len(ref[k-1]))+ref[k-1][::-1]
        assert mu[k]==expected,(L,b,k,mu[k],expected)
    print("period",L,"spacing",b,"order",n,"sources",len(source),"states",
          sum(sum(v) for v in hist.values()),"stable orders",upto,dict(T.stats))
    if L>n and not source:
        p,err=reduced_pressure(mu)
        assert len(p)==3*n+1 and err[0]<0<err[1]
        print("F",n+1,[(i,str(a)) for i,a in enumerate(p) if a],"error",tuple(map(str,err)))
    return hist


def frontier_check():
    # Force nontrivial interior states and translated sources. Check the
    # same boundary in the adaptive and unsplit sweeps without adding
    # their output to the independent field-coefficient reference set.
    sources=[(0,0,0),(1,2,3),(2,1,2),(3,3,1)]
    shown=direct(4,3,sources)
    for leaf in (2,3):
        T=Tower(4,4,3,leaf,sources)
        assert T.unpack(T.contract())==shown
        print("shifted source",len(sources),"period 4 leaf",leaf,dict(T.stats))
        if leaf==3:
            assert T.stats["max_frontier_states"]>100
    # A second cut with several genuine interior boxes.
    T=Tower(6,3,2,2)
    assert T.unpack(T.contract())==direct(6,2,())
    assert T.stats["max_frontier_states"]>10
    print("multi-cell test",dict(T.stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    root=Path(__file__).resolve().parent.parent
    ref=[r["klog"] for r in json.loads((root/"Field192.json").read_bytes())["cubic"]]
    ref.append(json.loads((root/"Eight192.json").read_bytes())["klog8"])
    frontier_check()
    check(2,2,8,1,[(0,0,0),(0,1,0)],ref)
    check(3,3,4,1,[],ref)
    check(4,2,2,1,[(3,3,3),(3,3,0)],ref)
    h=check(4,4,3,2,[],ref)
    assert check(4,2,3,1,[],ref)==h
    print("Residual extraction, all multiplicities, transmitted parities and two independent grid choices OK.")
