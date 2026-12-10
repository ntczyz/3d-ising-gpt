"""Independent high-temperature spin graph and square-walk checks for round 147."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json

import numpy as np


DIRS = ((1, 0), (-1, 0), (0, 1), (0, -1))
A, B = (1, 0), (0, 0)


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def spin_check(n):
    # All possible vertices of a disjoint path pair within two excess edges
    # of two straight vertical paths are present.
    sites = sorted({A, B} | {add(x, d) for x in (A, B) for d in DIRS})
    mask = {x: 1 << i for i, x in enumerate(sites)}
    edges = [mask[x] ^ mask[y] for x in sites for y in sites
             if x < y and (x[0] - y[0], x[1] - y[1]) in DIRS]
    rows = np.arange(1 << len(sites))
    D = 2*n + 2
    powers = [[m for m in rows if int(m).bit_count() == j] for j in range(len(sites)+1)]
    # Fourier/high-temperature row masks are the actual vertical edges.
    # Integer object arithmetic prevents intermediate overflow.
    def partition(bottom, top):
        v = np.zeros((len(rows), D+1), dtype=object)
        v[bottom, 0] = 1
        for level in range(n+1):
            for h in edges:
                v[:, 1:] = v[:, 1:] + v[rows ^ h, :-1]
            if level == n:
                return v[top]
            for j, ix in enumerate(powers):
                if not j:
                    continue
                if j <= D:
                    v[ix, j:] = v[ix, :D+1-j]
                v[ix, :j] = 0
        raise AssertionError
    from functools import lru_cache
    partition = lru_cache(None)(partition)
    def product(a, b):
        return np.convolve(a,b)[:D+1]
    z = partition(0,0)
    numerator = np.zeros(D+1, dtype=object)
    for y in (B, *DIRS):
        a,b,c,d = [mask[q] for q in (A,B,add(A,y),y)]
        numerator += (product(partition(a^b,c^d), z)
                      -product(partition(a^b,0),partition(0,c^d))
                      +product(partition(a,c),partition(b,d))
                      -product(partition(a,d),partition(b,c)))
    denom = 2*product(z,z)
    answer = []
    for i in range(D+1):
        u = numerator[i]-sum(answer[j]*denom[i-j] for j in range(i))
        assert u % denom[0] == 0
        answer.append(u//denom[0])
    assert answer == [0]*(2*n)+[1,0,(n+1)*(6*n+1)]
    return answer[-3:]


def elliptic(lam, cutoff=130):
    # Truncated power series at infinity, only to report a numerical cross-check.
    l = Q(lam)
    terms = [Q(4**j*comb(2*j,j)**2, l**(2*j+1)) for j in range(cutoff+1)]
    G = sum(terms)
    Gp = -sum((2*j+1)*v/l for j,v in enumerate(terms))
    R = (1-l*l/64)*G+l/32-1/(64*G)
    Rp = (1-l*l/64)*Gp-l*G/32+Q(1,32)+Gp/(64*G*G)
    ge = (l*G-1)/8
    gd = ((l*l-32)*G+l*(l*l-64)*Gp)/32
    assert abs(float(gd-sum(Q(j,j+1)*v for j,v in enumerate(terms)))) < 1.e-37
    s,d = ge/(2*G),l*ge/2-4*gd
    C = (l/2)*R-Q(5,4)+(l*l/4+8)*Rp+(d*d-s*s)/2
    return float(R),float(C)


def finite_difference(lam, radius):
    # Hard-core relative grid; evaluate the full, unsimplified matrix formula
    # C=(A R-I+R (B-lambda A)R)_ee.
    from scipy.sparse import coo_matrix, eye, lil_matrix
    from scipy.sparse.linalg import spsolve
    sites = [(x,y) for x in range(-radius,radius+1)
             for y in range(-radius,radius+1) if (x,y)!=(0,0)]
    order = {p:i for i,p in enumerate(sites)}
    edges = [(i,order[add(p,d)]) for i,p in enumerate(sites)
             for d in DIRS if add(p,d) in order]
    rows,cols = zip(*edges)
    J = coo_matrix(([1.]*len(rows), (rows,cols)), shape=(len(sites),len(sites))).tocsr()
    E = lil_matrix(J.shape)
    for p in DIRS:
        for q in DIRS:
            E[order[p],order[q]] = int(p==q)+int(p==(-q[0],-q[1]))-1
    A = 2*J
    B = 3*(J@J)-8*eye(J.shape[0])+E.tocsr()
    u = np.zeros(J.shape[0])
    u[order[(1,0)]] = 1
    h = spsolve((lam*eye(J.shape[0])-A).tocsc(),u)
    return h@u, (u@(A@h))-1+h@((B-lam*A)@h)


if __name__ == '__main__':
    exact = {n:spin_check(n) for n in range(1,7)}
    result = {'physical_spin_checks':exact, 'lambda':12}
    result['closed_formula_R_and_C'] = elliptic(12)
    result['relative_radius_16'] = finite_difference(12,16)
    assert max(abs(a-b) for a,b in zip(result['closed_formula_R_and_C'],
                                        result['relative_radius_16']))<1.e-11
    data = json.dumps(result, indent=2)
    Path(__file__).with_suffix('.json').write_text(data+'\n', encoding='utf8')
    print(data)
