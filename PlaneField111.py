"""Two independent exact checks: original six-layer spin weights and cluster fields."""
from fractions import Fraction
from itertools import product
import numpy as np


def check(r):
    sites = list(product(range(2),range(3)))
    edges = [(i,j) for i,(x,y) in enumerate(sites) for j,(u,v) in enumerate(sites)
             if abs(x-u)+abs(y-v)==1 and i<j]
    n = len(sites)
    spins = range(1<<n)
    def sign(s,i):
        return 1-2*((s>>i)&1)
    plane = [r**sum(sign(s,i)==sign(s,j) for i,j in edges) for s in spins]
    axial = [[r**(n-(a^b).bit_count()) for b in spins] for a in spins]
    z = sum(plane)
    i,j = 0,5
    g = Fraction(sum(plane[s]*sign(s,i)*sign(s,j) for s in spins),z)
    rho = Fraction(r*r-1,r*r+1)
    outer = 0
    # Enumerate all 64^3 free configurations of layers 1,3,5.
    for a in (0,1):
        outer = a
        def true_box(c):
            left = [axial[c][h]*plane[h]*axial[h][a] for h in spins]
            far = [axial[a][h]**2*plane[h] * (3 if sign(h,2)>0 else 1) for h in spins]
            return plane[c]*plane[a]**2*sum(l*f*t for l in left for f in far for t in left)
        ref = a^((1<<n)-1)
        w = [true_box(ref^s) for s in (0,1<<i,1<<j,(1<<i)|(1<<j))]
        assert Fraction(w[0]*w[3],w[1]*w[2]) == (1+sign(a,i)*sign(a,j)*rho**2*g)**2
    defects = (0,1,3,5)
    raw = sum(Fraction(plane[s])*Fraction(r)**sum(sign(s,i)*sign(outer,i)
                                                    for i in defects) for s in spins)
    cluster = Fraction(0)
    for f in range(1<<len(edges)):
        roots = list(range(n))
        def find(i):
            while roots[i]!=i:
                i = roots[i]
            return i
        for k,(i,j) in enumerate(edges):
            if f>>k&1:
                roots[find(i)] = find(j)
        totals = {find(i):0 for i in range(n)}
        for i in defects:
            totals[find(i)] += sign(outer,i)
        factor = Fraction((r-1)**f.bit_count())
        for h in totals.values():
            factor *= Fraction(r)**h+Fraction(r)**(-h)
        cluster += factor
    assert raw==cluster
    print("exp(2K)",r,"correlation",g,"aligned odds",(1+rho**2*g)**2)


if __name__=="__main__":
    for weight in (2,3,5):
        check(weight)
    # Actual 4x4 torus, one marked site on each row.
    state = np.arange(1<<16)
    spin = [1-2*((state>>i)&1) for i in range(16)]
    sheet = sum(spin[4*i+j]*(spin[4*((i+1)%4)+j]+spin[4*i+(j+1)%4])
                for i in range(4) for j in range(4))
    fourier = 0
    for a in product((-1,1),repeat=4):
        field = sum(s*spin[5*i] for i,s in enumerate(a))
        maximum = int(np.max(sheet+2*field))
        assert maximum == 32+2*abs(sum(a))
        fourier += int(np.prod(a))*2*(maximum-32)
    assert fourier == -2*16
    print("4x4 torus, fourth-order log-weight slope",fourier//16)
