"""Double a (111) periodic section via two small kernels and boundary labels.

a,b are relative aligned/antialigned weights. Each new plane adds 3*N
bonds, so subtract 1.5*log(a*b) from the log eigenvalue per site.
"""
from fractions import Fraction
from math import log, prod
import numpy as np
import sympy as sp


def kernel(nx, ny, a, b, cut=False):
    size = nx*ny
    edges = []
    for x in range(nx):
        for y in range(ny):
            i = x*ny+y
            edges.extend([(i,i),(x*ny+(y-1)%ny,i)])
            if x or not cut:
                edges.append((((x-1)%nx)*ny+y,i))
    bits = np.arange(1 << size)
    disagree = np.zeros((len(bits),len(bits)),dtype=np.int32)
    for src, dst in edges:
        disagree += ((bits[:,None] >> src) ^ (bits[None,:] >> dst)) & 1
    lookup = np.array([a**(len(edges)-d)*b**d for d in range(len(edges)+1)],dtype=object)
    return lookup[disagree]


def triangle_seed(nx,ny,a,b):
    # Exact star-triangle row sum r(s) proportional to exp(J*E_triangle).
    result = []
    for s in range(1 << (nx*ny)):
        value = 1
        for x in range(nx):
            for y in range(ny):
                neighbors=[x*ny+y, ((x-1)%nx)*ny+y, x*ny+(y-1)%ny]
                k=sum((s >> i)&1 for i in neighbors)
                value *= a**k*b**(3-k)+a**(3-k)*b**k
        result.append(value)
    return np.array(result,dtype=object)


class Doubled:
    def __init__(self,nx,ny,a,b):
        self.nx,self.ny,self.a,self.b=nx,ny,a,b
        self.d=1 << (nx*ny)
        rings=1 << ny
        self.groups=[np.flatnonzero((np.arange(self.d) >> ((nx-1)*ny))==i) for i in range(rings)]
        core=kernel(nx,ny,a,b,cut=True)
        self.blocks={}
        for i,group in enumerate(self.groups):
            for j in range(rings):
                weights=[a**(ny-(j^(t%rings)).bit_count()) * b**((j^(t%rings)).bit_count())
                         for t in range(self.d)]
                self.blocks[i,j]=core[group,:]*np.array(weights,dtype=object)

    def apply(self, v):
        result=np.empty_like(v)
        for i,ix in enumerate(self.groups):
            for j,jx in enumerate(self.groups):
                result[np.ix_(ix,jx)] = self.blocks[i,j] @ v @ self.blocks[j,i].T
        return result

    def seed(self):
        return triangle_seed(2*self.nx,self.ny,self.a,self.b).reshape(self.d,self.d).T.copy()


def translation_orbit_count(nx,ny):
    unseen=set(range(1 << (nx*ny)))
    count=0
    full=(1 << (nx*ny))-1
    while unseen:
        s=min(unseen)
        for dx in range(nx):
            for dy in range(ny):
                t=sum(((s>>(x*ny+y))&1)<<(((x+dx)%nx)*ny+(y+dy)%ny)
                      for x in range(nx) for y in range(ny))
                unseen.discard(t)
                unseen.discard(t^full)
        count+=1
    return count


def rank_mod(rows, p):
    basis={}
    for row in rows:
        v=[int(q)%p for q in row]
        for i,b in sorted(basis.items()):
            f=v[i]
            v=[(x-f*y)%p for x,y in zip(v,b)]
        i=next((i for i,x in enumerate(v) if x),None)
        if i is not None:
            inv=pow(v[i],-1,p)
            basis[i]=[x*inv%p for x in v]
    return len(basis)


def scalar_recurrence(op):
    # Positive readout (all-up state) and positive triangular input.
    # Invariant plane states are constant on the translation/spin-flip orbits.
    dim=translation_orbit_count(2*op.nx,op.ny)
    vec=op.seed()
    samples=[]
    for _ in range(2*dim):
        samples.append(vec[0,0])
        vec=op.apply(vec)
    hankel=[samples[i:i+dim] for i in range(dim)]
    rank=rank_mod(hankel,1000003)
    mat=sp.Matrix([row[:rank] for row in hankel[:rank]])
    rhs=sp.Matrix([-samples[i+rank] for i in range(rank)])
    from sympy.polys.matrices import DomainMatrix
    numerator,denominator=DomainMatrix.from_Matrix(mat).solve_den(DomainMatrix.from_Matrix(rhs))
    coeff=[Fraction(int(u),int(denominator)) for u in numerator.to_Matrix()]
    assert all(x.denominator==1 for x in coeff)
    coeff=[int(x) for x in coeff]
    v=op.seed()
    acc=v.copy()
    for c in reversed(coeff):
        acc=op.apply(acc)+c*v
    assert not any(acc.flat)  # Exact every-coordinate annihilation test.
    x=sp.Symbol("x")
    polynomial=sp.Poly.from_list([1]+list(reversed(coeff)),x)
    factors=polynomial.factor_list()[1]
    print("invariant states, recurrence degree, factor degrees:",dim,rank,[(f.degree(),m) for f,m in factors])
    return polynomial


def bounds(op):
    n=2*op.nx*op.ny
    v=op.seed()
    for k in range(13):
        w=op.apply(v)
        if k in (0,1,4,8,12):
            ratios=[Fraction(int(x),int(y)) for x,y in zip(w.flat,v.flat)]
            lo,hi=min(ratios),max(ratios)
            shift=1.5*log(op.a*op.b)
            print(k,*(f"{(log(q.numerator)-log(q.denominator))/n-shift:.11f}" for q in (lo,hi)))
        v=w


if __name__=="__main__":
    op=Doubled(2,2,14,9)
    seed=op.seed()
    # Independent direct doubled lattice for this test only.
    big=kernel(4,2,14,9)
    probe=np.arange(256,dtype=object).reshape(16,16)
    assert np.array_equal(op.apply(probe).T.ravel(),big @ probe.T.ravel())
    assert np.array_equal(big.sum(axis=1),seed.T.ravel())
    poly=scalar_recurrence(op)
    bounds(op)
