"""Reconstruct the n=2 corner by summing four interior rows, then check resultants."""
from itertools import product
from math import prod
from hashlib import sha256
import sympy as sp
from Flip157 import residual, quotients, char

p=1013


def direct(a,b):
    spins=list(product((1,-1),repeat=2))
    D=[(b+a*x*y)%p for x,y in spins]
    V=[[prod(b+a*i*j for i,j in zip(x,y))%p for y in spins] for x in spins]
    L=list(product(range(4),repeat=2))
    def entry(u,v):
        return sum(D[i]*D[j]*D[k]*D[l]*
                   V[u[0]][i]*V[u[1]][j]*V[v[0]][i]*V[v[1]][k]*
                   V[i][j]*V[i][k]*V[j][l]*V[k][l]
                   for i,j,k,l in product(range(4),repeat=4))%p
    C=sp.Matrix([[entry(u,v) for v in L] for u in L])
    blocks=[sp.diag(*[D[i]*D[j]*V[c][i]*V[i][j]%p for i,j in L])*C for c in (0,1)]
    return blocks,D


def trim(f):
    i=0
    while i<len(f) and not f[i]:
        i+=1
    return f[i:]


def rem(f,g):
    h=f[:]
    t=pow(g[0],-1,p)
    for i in range(len(f)-len(g)+1):
        a=t*h[i]%p
        if a:
            for j,b in enumerate(g):
                h[i+j]=(h[i+j]-a*b)%p
    return trim(h)


def result(f,g):
    # Evaluate Res(f,g) by reducing g against f on the roots of f.
    acc=1
    while f and g:
        m,n=len(f)-1,len(g)-1
        if not m:
            return acc*pow(f[0],n,p)%p
        if not n:
            return acc*pow(g[0],m,p)%p
        r=rem(g,f)
        d=len(r)-1
        acc=acc*pow(f[0],n-d,p)*(-1 if m*d%2 else 1)%p
        f,g=r,f
    return 0


def gcd(f,g):
    while g:
        f,g=g,rem(f,g)
    return f


def test(a,b):
    (A,B),D=direct(a,b)
    for wt in (0,1):
        P=char(D[0]**wt*(A**4),p)*char(D[1]**wt*(B**4),p)
        R=quotients(P,p)
        f=[int(c)%p for c in P.all_coeffs()]
        h=[int(c)%p for c in R.all_coeffs()]
        N=P.degree()
        assert N==32 and len(h)==993 and f[-1]
        # R has degree 992, so equality at 1012 field points fixes it uniquely.
        for s in range(p):
            if s==1:
                continue
            g=trim([c*pow(s,N-j,p)%p for j,c in enumerate(f)])
            v=0
            for c in h:
                v=(v*s+c)%p
            assert result(f,g)==pow(f[-1]*(s-1),N,p)*v%p
        deg=[]
        y=h[:]
        while len(y)>1:
            deg.append(len(y)-1)
            der=[(len(y)-1-i)*c%p for i,c in enumerate(y[:-1])]
            y=gcd(y,der)
        print(a,b,"D exponent",wt,"1012 checks passed","gcd degrees",deg+[0])
        assert len(deg)<=3
        print("R sha256 =",sha256(str(h).encode()).hexdigest())


def frobenius():
    L=sp.Poly(residual.as_expr(),*residual.gens,modulus=3)
    x=sp.Poly(residual.gens[0],*residual.gens,modulus=3)
    a=x
    for i in range(1,49):
        a=(a**3).rem(L)
        if i in (16,24):
            assert L.gcd(a-x).degree()==0
    assert (a-x).is_zero
    print("Rabin test for degree 48 modulo 3 passed")


if __name__=="__main__":
    frobenius()
    test(2,9)
    test(166,168)

