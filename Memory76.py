"""Exact finite transfer, spin-degree block elimination, and modular Hankel certificates."""
from collections import Counter
from itertools import combinations

import sympy as sp


def grid(rows, cols):
    edges = [(s,s+1) for s in range(rows*cols) if s%cols+1 < cols]
    edges += [(s,s+cols) for s in range((rows-1)*cols)]
    return edges


def sources(rows,cols):
    t = sp.Symbol("t")
    terms = [Counter() for _ in range(1<<(rows*cols))]
    for k in range(len(grid(rows,cols))+1):
        for subset in combinations(grid(rows,cols),k):
            mask = 0
            for i,j in subset:
                mask ^= (1<<i)|(1<<j)
            terms[mask][k] += 1
    return [sp.Poly.from_dict(dict(a),t,domain=sp.ZZ) for a in terms]


def orbits(rows,cols):
    def images(s):
        ret=set()
        for flip_y in (0,1):
            for flip_x in (0,1):
                for swap in range(2 if rows==cols else 1):
                    z=0
                    for i in range(rows*cols):
                        r,c=divmod(i,cols)
                        if swap: r,c=c,r
                        if flip_y: r=rows-1-r
                        if flip_x: c=cols-1-c
                        if s>>i&1: z|=1<<(r*cols+c)
                    ret.add(z)
        return sorted(ret)
    return sorted({tuple(images(s)) for s in range(1<<(rows*cols)) if s.bit_count()%2==0},
                  key=lambda o:(o[0].bit_count(),o[0]))


def rank_mod(matrix,p):
    a=[[int(z)%p for z in row] for row in matrix.tolist()]
    r=0
    for j in range(matrix.cols):
        pivot=next((i for i in range(r,len(a)) if a[i][j]),None)
        if pivot is None: continue
        a[r],a[pivot]=a[pivot],a[r]
        v=pow(a[r][j],-1,p)
        for i in range(r+1,len(a)):
            q=a[i][j]*v%p
            a[i]=[(x-q*y)%p for x,y in zip(a[i],a[r])]
        r+=1
    return r


def analyze(rows,cols,A,p=1009):
    w=sources(rows,cols)
    zero=w[0]
    six=[s for s in range(len(w)) if s.bit_count()==6]
    # [u^6] of true minus truncated four-point function = num / w0^3.
    num=sum(w[s]*(zero*w[A^s]-w[A]*w[s]) for s in six)
    print("grid, six-term first monomial, denominator constant",rows,cols,num.terms()[-1],zero.TC())
    def residues(n): return sp.Matrix(n.rows,n.cols,lambda i,j:int(n[i,j])%p)
    at=5*pow(23,-1,p)%p
    c=[int(f.eval(at))%p for f in w]
    orb=orbits(rows,cols)
    # Unnormalized transfer and free initial vector, all at equal physical couplings.
    T=sp.Matrix([[sum(c[a[0]^b] for b in col)*pow(at,col[0].bit_count(),p)%p
                  for col in orb] for a in orb])
    low=sum(o[0].bit_count()<=4 for o in orb)
    H=T[low:,low:]
    h=sp.Matrix([c[o[0]] for o in orb[low:]])
    i=next(i for i,o in enumerate(orb) if A in o)
    # Scalar output due to a high-degree excursion starting at the free initial high vector.
    row=T[i:i+1,low:]
    moments=[]
    for _ in range(2*H.rows-1):
        moments.append(int((row*h)[0])%p)
        h=residues(H*h)
    hankel=sp.Matrix(H.rows,H.rows,lambda i,j:moments[i+j])
    rk=rank_mod(hankel,p)
    print("low, high, scalar rank, leading minor, prime",low,H.rows,rk,int(hankel[:rk,:rk].det())%p,p)
    print("rank of high-to-low and low-to-high",rank_mod(T[:low,low:],p),rank_mod(T[low:,:low],p))
    print("moments",moments)
    if (rows,cols)==(3,3):
        assert num.terms()[-1]==((6,),164)
        assert H.rows==19 and rk==18
        if p==1009:
            assert int(hankel[:18,:18].det())%p==646
        # An exact rational null vector at this temperature, independent of modular tests.
        f=sp.Rational(5,23)
        c_exact=[v.eval(f) for v in w]
        v={95:1,125:-1,245:1}
        for a in orb:
            b=a[0]
            got=sum(weight*f**6*sum(c_exact[b^s] for s in col)
                    for col in orb if (weight:=v.get(col[0],0)))
            assert got==v.get(b,0)*f**6*(1-f*f)**6
    return moments


if __name__=="__main__":
    analyze(2,3,0b001111)
    analyze(3,3,sum(1<<i for i in (1,3,5,7)))
