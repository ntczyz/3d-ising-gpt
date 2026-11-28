"""Whole 4^3 cube: exact second-order mass in negative opposite-plane entries."""
import numpy as np
from Interference109 import Dirichlet
from PinnedZero109 import zero_order
from math import comb


def walsh(values):
    out = values.copy()
    step = 1
    while step < out.size:
        blocks = out.reshape(-1,2,step)
        p,q = blocks[:,0].copy(),blocks[:,1].copy()
        blocks[:,0],blocks[:,1] = p+q,p-q
        step *= 2
    return out


def physical():
    grid = Dirichlet(4)
    n = grid.n
    size = 1<<n
    s = np.empty(size,dtype=np.int64)
    energy = np.empty_like(s)
    for a in range(size):
        x,_,y,_ = grid.moves(a)
        edges = (x&a).bit_count()+(y&a).bit_count()
        s[a] = (-1)**((a.bit_count()+edges)%2)
        energy[a] = 2*n-2*((x^a).bit_count()+(y^a).bit_count())
    spec = walsh(s)
    insertion = walsh(s*energy)
    total = 0
    for d in range(size):
        if spec[d]:
            continue  # All a with c=a xor d have positive sign.
        f = int(insertion[d])
        g = [0 if d>>i&1 else 2*int(spec[d^(1<<i)]) for i in range(n)]
        norm = f*f+sum(x*x for x in g)
        mask = grid.H(d)
        if mask==0:
            twisted = norm
        elif mask.bit_count()==1:
            twisted = 2*f*g[mask.bit_length()-1]
        elif mask.bit_count()==2:
            twisted = 2*g[mask.bit_length()-1]*g[(mask&-mask).bit_length()-1]
        else:
            twisted = 0
        total += norm-int(s[d])*twisted
    assert total == 32*2*size**2
    return total//(2*size**2)


def binary(l):
    grid = Dirichlet(l)
    def advance(x,z):
        x ^= z
        return x,grid.H(x)^z
    all_bonds = set()
    for i in range(l*l):
        v = 1<<i
        for kind in range(3):
            if kind==2:
                x,z = v,grid.H(v)
            else:
                x,z = 0,v^grid.moves(v)[2*kind]
            start = x,z
            orbit = []
            for _ in range(l):
                label = (x,z)
                assert label not in all_bonds
                all_bonds.add(label)
                orbit.append(label)
                x,z = advance(x,z)
            assert (x,z)==start
            for j,(x,z) in enumerate(orbit):
                k = (-j if kind!=2 else -j-1)%l
                assert (x,z^grid.H(x))==orbit[k]
    return (3*l**3-4*l*l)//4


if __name__=="__main__":
    print("Direct all-boundary transfer coefficient:",physical())
    assert 2*zero_order(Dirichlet(4),5)==4
    for l in (4,8,16,32,64):
        m = (3*l**3-4*l*l)//2
        p,total = 0,1
        while total+comb(m,p+1)<=1<<(l*l-2*l-2):
            p += 1
            total += comb(m,p)
        print("Three-quarter lower bound",l,2*p+2)
    for l in (4,8,16):
        print("Pauli orbits",l,binary(l))
