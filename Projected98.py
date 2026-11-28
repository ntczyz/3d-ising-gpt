"""Independent finite-box enumeration of [y² z²] log(even-subgraph polynomial).

A transverse edge insertion toggles the parity of all longitudinal cuts
between its height and the left wall, on both of its endpoint columns.
The xor of the toggles is the unique candidate for the longitudinal edges.
"""
from collections import Counter
from itertools import combinations
from math import comb


def mixed(nx, ny, nz):
    def make(dy,dz):
        result = []
        for y in range(ny-dy):
            for z in range(nz-dz):
                left = y*nz+z
                right = (y+dy)*nz+z+dz
                ends = (1<<left)|(1<<right)
                for x in range(nx):
                    segment = (1<<x)-1
                    cuts = (segment << (nx*left)) | (segment << (nx*right))
                    result.append((ends,cuts))
        states = {}
        for (a,f),(b,g) in combinations(result,2):
            states.setdefault(a^b,[]).append(f^g)
        return states
    ys = make(1,0)
    zs = make(0,1)
    p = Counter()
    for ends, cuts in ys.items():
        for a in cuts:
            for b in zs.get(ends,()):
                p[(a^b).bit_count()] += 1
    for a in ys[0]:
        for b in zs[0]:
            p[a.bit_count()+b.bit_count()] -= 1
    return p


def predicted(k):
    return sum(w*comb(k-i+2,2) for i,w in enumerate([1,13,13,1]) if k>=i)


if __name__ == "__main__":
    # At x^(2k) each contributing configuration spans at most k cuts.
    for ny,nz in [(2,2),(2,3),(3,3)]:
        smaller, larger = (mixed(nx,ny,nz) for nx in (8,9))
        result = [larger[2*k]-smaller[2*k] for k in range(8)]
        assert result == [(ny-1)*(nz-1)*predicted(k) for k in range(8)]
        print((ny,nz),result)
