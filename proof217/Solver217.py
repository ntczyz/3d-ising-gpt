"""Exact rational stages of the 3D zero-field ferromagnetic Ising solution.

v = exp(-2*K). Public examples and a bounded cross-check are in Check217.py.
Every finite expression is explicit. Unlimited searches terminate mathematically,
but time and memory grow exponentially in the frontier and can be prohibitive.
"""
from fractions import Fraction as Q
from itertools import count, product
import json
from pathlib import Path

origin = (0, 0, 0)
axes = tuple(tuple(s*(i == j) for i in range(3)) for j in range(3) for s in (-1,1))
C = 8 * 576**14 + 7
B = 336 * C * (32**2 + 32**3)


def add(u,v):
    return tuple(i+j for i,j in zip(u,v))


def box(n):
    return set(product(range(-n,n+1),repeat=3))


def shape(points,n):
    small = box(n)
    return {add(a,b) for a in points for b in small}


def rational(v):
    if isinstance(v,float):
        raise TypeError("give v as a Fraction or an exact string")
    return Q(v)


def contract(vertices,v,plus,points=(),signs=None,block=()):
    """Return (observable, E[(sum over block)^2]) by individual vertex elimination.

    signs=None means a spin product on points. A sign map instead means the
    probability of one specified configuration. Use a nonempty box at v=0
    for a well-defined plus-limit or free mixture on every component.
    """
    v = rational(v)
    V = sorted(set(vertices))
    A = set(points)
    S = set(block)
    if not (0<=v<=1 and A<=set(V) and S<=set(V)):
        raise ValueError("check the temperature and the marked sets")
    if signs is not None and (set(signs)!=A or not set(signs.values())<={1,-1}):
        raise ValueError("need exactly one +/-1 mark for each point")
    index = {x:i for i,x in enumerate(V)}
    adj = [[index[y] for a in axes if (y:=add(x,a)) in index] for x in V]
    retire = [0]*len(V)
    for i,lst in enumerate(adj):
        retire[max([i]+lst)] |= 1<<i
    # State bits are present only at old sites having a future neighbour.
    # Accumulate Z, signed numerator, first and second moments of the spin sum.
    rows = {0:(1,1,0,0)}
    for i,x in enumerate(V):
        previous = sum(1<<j for j in adj[i] if j<i)
        degree = previous.bit_count()
        wall = (6-len(adj[i])) if plus else 0
        weights = [v.numerator**l * v.denominator**(degree+wall-l)
                   for l in range(degree+wall+1)]
        fresh = {}
        for mask,(z,f,m,h) in rows.items():
            negative = (mask & previous).bit_count()
            for spin in (1,-1):
                b = int(spin<0)
                cost = negative if b==0 else degree-negative+wall
                w = weights[cost]
                if w==0:
                    continue
                key = (mask | (b<<i)) & ~retire[i]
                mark = 1
                if x in A:
                    mark = spin if signs is None else int(signs[x]==spin)
                t = spin if x in S else 0
                Z,F,M,H = fresh.get(key,(0,0,0,0))
                fresh[key] = (Z+w*z, F+w*f*mark, M+w*(m+t*z), H+w*(h+2*t*m+t*t*z))
        rows = fresh
    assert len(rows)==1 and 0 in rows
    z,f,_,h = rows[0]
    return Q(f,z),Q(h,z)


def polynomial(L,plus,v):
    """Use complete coefficients produced by Witness217, without interpolation."""
    v=rational(v)
    path=Path(__file__).with_name(('Plus' if plus else 'Free')+str(L)+'-217.json')
    data=json.loads(path.read_text(encoding="utf8"))
    if data['L']!=L or data['plus']!=plus:
        raise ValueError("mismatched polynomial")
    def horner(a):
        z=Q(0)
        for c in reversed(a):
            z=z*v+c
        return z
    return 1-2*horner(data['D'])/horner(data['Z'])


def bounds(n,v,supplement=True):
    """Return U = positive-box magnetization, L = lower bound on m^2.
    With supplement use the local free-bond certificate for short stages.
    The exact free blocks (r>=7) are necessary for arbitrary precision.
    """
    if n<1:
        raise ValueError("radius must be positive")
    v=rational(v)
    if not 0<=v<=1:
        raise ValueError("temperature outside the physical interval")
    if v==0:
        r=max(2*n+1,2**24 if supplement else 1)
        return Q(1),max(Q(0),1-Q(6,r))
    if v==1:
        return Q(0),Q(0)
    V=box(n)
    U=polynomial(3,True,v) if n==1 else contract(V,v,True,[origin])[0]
    L=Q(0)
    if supplement:
        loss=1-polynomial(4,False,v)
        # Any positive integer R is valid independently of n in the path test.
        for k in range(1,25):
            r=2**k
            L=max(L,1-(r-Q(1,r))*loss-Q(6,r))
    # r^3 spins in the central block. For r<=6 the lower bound is <=0.
    for r in range(7,2*n+2):
        block=product(range(-(r//2),r-r//2),repeat=3)
        second=contract(V,v,False,block=block)[1]
        L=max(L,second/r**6-Q(6,r))
    if not 0<=L<=U**2<=1:
        raise ArithmeticError("inner and outer bounds crossed")
    return U,L


def passes(U,L,delta):
    """Exact rational form of U-sqrt(L) <= delta."""
    return max(Q(0),U-delta)**2<=L


def grid(n,delta,mesh=None):
    """A finite test uniform in v on [0,1]. Left endpoint upper, right lower."""
    delta=rational(delta)
    if delta<=0:
        raise ValueError("positive tolerance required")
    mesh=n if mesh is None else mesh
    if not isinstance(mesh,int) or mesh<1:
        raise ValueError("positive integer mesh required")
    U=bounds(n,0)[0]
    for i in range(1,mesh+1):
        newU,L=bounds(n,Q(i,mesh))
        if not passes(U,L,delta):
            return False
        U=newU
    return True


def required(eps,k=None):
    """Sufficient magnetization gap for a fixed k or all support sizes."""
    eps=rational(eps)
    if eps<=0 or eps>1:
        raise ValueError("need 0 < tolerance <= 1")
    if k is not None:
        if k<0:
            raise ValueError("invalid cardinality")
        return eps/max(k,1)
    return min(eps**2/(2*B), 2*C*(eps/(2*C))**5)


def choose_radius(eps,*,k=None,v=None,first=1,last=None):
    """Return a certified radius. Use last to limit the work on real hardware.
    Without last this is the exact terminating index definition.
    v=None certifies every temperature and k=None every cardinality.
    """
    delta=required(eps,k)
    if v is not None and rational(v) in (0,1) and first>0 and (last is None or last>=first):
        return first
    for n in count(first):
        if last is not None and n>last:
            return None
        if v is None:
            good=grid(n,delta)
        else:
            U,L=bounds(n,v)
            good=passes(U,L,delta)
        if good:
            return n


def stage(points,n,v,signs=None):
    """One finite rational approximant, with the same plus law for all outputs."""
    A=set(points)
    if n<1:
        raise ValueError("need a full nearest-neighbour layer")
    return contract(shape(A,n),v,True,A,signs)[0]


def approximant(points,j,v,signs=None,*,last=None):
    """Use a temperature-independent index for a dyadic rational-function term."""
    A=set(points)
    n=choose_radius(Q(1,2**j),k=len(A),last=last)
    if n is None:
        raise RuntimeError("requested finite search cap exhausted")
    return n,stage(A,n,v,signs)
