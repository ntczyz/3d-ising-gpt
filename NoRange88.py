"""Independent finite-theta check, by enumerating spins and solving Gv=e_u."""
from math import prod
from itertools import product
from fractions import Fraction

from sympy import Matrix, zeros


def theta_check():
    arms = [[0,2,1], [0,3,4,1], [0,5,6,7,1]]
    numbers = [(1,7),(2,11),(3,13),(4,17),(5,19),(2,5),(3,7),(4,9),(5,11)]
    edges = [edge for arm in arms for edge in zip(arm,arm[1:])]
    moment = [[0]*8 for _ in range(8)]
    partition = 0
    for spin in product((-1,1), repeat=8):
        weight = prod(b+a*spin[i]*spin[j] for (i,j),(a,b) in zip(edges,numbers))
        partition += weight
        for i in range(8):
            for j in range(8):
                moment[i][j] += weight*spin[i]*spin[j]
    unit = zeros(8,1)
    unit[0] = partition
    calculated = Matrix(moment).LUsolve(unit)[1]
    weights = list(map(lambda p: Fraction(*p),numbers))
    p,q,r = prod(weights[:2]),prod(weights[2:5]),prod(weights[5:])
    D = lambda a,b,c: 1+b*c-a*(b+c)
    expected = -4*p*q*r*(1+p*q+p*r+q*r)/(D(p,q,r)*D(q,r,p)*D(r,p,q))
    assert calculated == expected
    return expected


if __name__ == "__main__":
    print(theta_check())
