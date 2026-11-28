"""Outward rational enclosures for an infinite cubic Ising two-point function.

Expands directed paths only to a cutoff. The rigorous upper envelope counts
additional axial reversals and all omitted transverse paths by total mass.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, isqrt


def planar_segments(cut):
    moves = Counter()
    def visit(x,y,seen):
        n = len(seen)-1
        if n:
            moves[n,x,y] += 1
        if n < cut:
            for a,b in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
                if (a,b) not in seen:
                    visit(a,b,seen|{(a,b)})
    visit(0,0,{(0,0)})
    return moves


def directed(moves, total, distances):
    # j nonempty occupied axial levels; choose their positions independently.
    current = Counter({(0,0,0):1})
    polynomials = {d:([0]*(total+1),[0]*(total+1)) for d in distances}
    for j in range(total+1):
        level = [0]*(total+1)
        center = [0]*(total+1)
        for (k,i,l),v in current.items():
            level[k] += v
            if i == l == 0:
                center[k] += v
        for d,(all_sites,origin) in polynomials.items():
            count = comb(d+1,j) if j<=d+1 else 0
            for k in range(j,total+1):
                all_sites[k] += count*level[k]
                origin[k] += count*center[k]
        next_level = Counter()
        for (k,i,l),v in current.items():
            for (h,a,b),weight in moves.items():
                if k+h<=total:
                    next_level[k+h,i+a,l+b] += v*weight
        current = next_level
    return polynomials


def enclose(u,d,cut,total,moves,all_sites,origin):
    a = 1+sum(v*u**h for (h,_,_),v in moves.items()) + 4*3**cut*u**(cut+1)/(1-3*u)
    c = 1+(2*a-1)*u*u
    discriminant = c*c-4*(a*u)**2
    assert c>2*a*u and 5*u<1
    scale = 10**28
    low_sqrt = Q(isqrt(discriminant.numerator*scale**2//discriminant.denominator),scale)
    upper_mass = a*(1-u*u)/low_sqrt * (2*a/(c+low_sqrt))**d
    retained = sum(v*u**k for k,v in enumerate(all_sites))
    retained_center = sum(v*u**k for k,v in enumerate(origin))
    hit = 12*u**4+6*5**5*u**6/(1-5*u)
    lower = retained_center*(1-(d+1+total)*hit)
    upper = retained_center+upper_mass-retained
    precision = 10**6
    assert 0<lower<=upper
    return int(lower*precision), -((-upper*precision).__floor__())


if __name__ == '__main__':
    distances = [50,100,200]
    cut,total = 5,24
    moves = planar_segments(cut)
    for d,(all_sites,origin) in directed(moves,total,distances).items():
        lo,hi = enclose(Q(1,d),d,cut,total,moves,all_sites,origin)
        print(f'd={d} u=1/{d}: [{lo/10**6:.6f}, {hi/10**6:.6f}]')
