"""Zero-field simple-cubic two-point coefficients by conditional spin summation."""
from functools import lru_cache
from math import comb

DIRECTIONS = ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
MASKS = range(64)


def local_series(order):
    # Walsh multiplication of spin monomials uses symmetric difference.
    # Divide the odd part of prod(1+t*s_j) by its even part, degree by degree.
    rows = []
    for n in range(order+1):
        row = [int(m.bit_count()==n and n%2==1) for m in MASKS]
        for b in MASKS:
            k = b.bit_count()
            if k and k%2==0 and k<=n:
                for m in MASKS:
                    row[m] -= rows[n-k][m^b]
        rows.append(row)
    return rows


def plane_series(d,excess,offsets):
    order = d+excess
    rows = local_series(order)
    bymask = [[(k,rows[k][m]) for k in range(1,order+1) if rows[k][m]] for m in MASKS]

    def evaluate(state,n):
        if not state:
            return int(n==0)
        # Each edge crosses exactly one axial unit cut. An odd number of
        # sources on one side forces at least one edge across that cut.
        distance = 0
        for coordinates in zip(*state):
            v = sorted(coordinates)
            distance += sum(b-a for a,b in zip(v[::2],v[1::2]))
        if distance>n or (n-distance)%2:
            return 0
        return inside(state,n)

    @lru_cache(None)
    def inside(state,n):
        p = state[0]
        rest = set(state[1:])
        neighbors = [tuple(a+b for a,b in zip(p,v)) for v in DIRECTIONS]
        result = 0
        for m,terms in enumerate(bymask):
            if not terms or terms[0][0]>n:
                continue
            new = tuple(sorted(rest^{q for j,q in enumerate(neighbors) if (m>>j)&1}))
            for k,c in terms:
                if k>n:
                    break
                result += c*evaluate(new,n-k)
        return result

    result = {}
    for y,z in offsets:
        state = ((0,0,0),(d,y,z))
        result[y,z] = [evaluate(state,d+k) for k in range(excess+1)]
    inside.cache_clear()
    return result


def axial(d,excess):
    return plane_series(d,excess,[(0,0)])[0,0][::2]


if __name__ == "__main__":
    for d in range(1,13):
        row = axial(d,6)
        assert row[:3] == [1,4*comb(d+1,2),d*(3*d+5)*(d*d+3*d+6)//2]
        newton = [456,1892,4128,5620,4608,2080,400]
        assert row[3] == sum(c*comb(d-1,j) for j,c in enumerate(newton))
        print(d,*row,flush=True)
