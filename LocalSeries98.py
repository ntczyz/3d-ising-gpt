"""Uniform infinite-lattice nearest-neighbor correlation by conditional spin summation.

All divisions are formal with unit constant term. The recursion strictly lowers
the requested coefficient order, without constructing a transverse transfer matrix.
"""
from functools import cache
from sys import argv


def correlation(dim, order, distance=1):
    origin = (0,)*dim
    neighbors = [tuple(sign*int(i == j) for i in range(dim))
                 for j in range(dim) for sign in (-1, 1)]
    count = 2**len(neighbors)
    # Walsh monomials multiply by symmetric difference of their masks.
    coeff = [[0]*count for _ in range(order+1)]
    for k in range(1, order+1):
        for mask in range(count):
            coeff[k][mask] = int(mask.bit_count() == k and k%2 == 1) - sum(
                coeff[k-h.bit_count()][mask ^ h] for h in range(1,count)
                if h.bit_count()%2 == 0 and h.bit_count() <= k)
    subsets = [tuple(neighbors[j] for j in range(len(neighbors)) if mask>>j & 1)
               for mask in range(count)]
    updates = [[(s,c) for s,c in zip(subsets,row) if c] for row in coeff]

    @cache
    def value(points, k):
        if not points:
            return int(k==0)
        if len(points)>2*k:
            return 0
        # Every separating coordinate cut with an odd number of marked sites
        # on one side needs at least one edge across it.
        span = 0
        for coordinate in zip(*points):
            xs = sorted(coordinate)
            span += sum(xs[j+1]-xs[j] for j in range(0,len(xs),2))
        if span>k or (span-k)%2:
            return 0
        other = set(points[1:])
        result = 0
        for h in range(1,k+1,2):
            for subset,c in updates[h]:
                shifted = [tuple(a+b for a,b in zip(points[0],d)) for d in subset]
                sites = sorted(other.symmetric_difference(shifted))
                if len(sites)>2*(k-h):
                    continue
                reduced = tuple(tuple(a-b for a,b in zip(s,sites[0])) for s in sites)
                result += c*value(reduced,k-h)
        return result

    source = (origin,(distance,)+(0,)*(dim-1))
    for k in range(distance,order+1,2):
        yield k,value(source,k)

if __name__=='__main__':
    limit = int(argv[1]) if len(argv)>1 else 9
    for dim in [2,3]:
        for k,c in correlation(dim,limit):
            print(dim,k,c,flush=True)
