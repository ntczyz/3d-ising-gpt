"""Two independent exact finite-height derivations of the doubled-edge tree log jet."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import factorial, prod
from operator import xor
from functools import reduce


@cache
def partitions(items):
    if not items:
        return ((),)
    first, *rest = items
    result = []
    for blocks in partitions(tuple(rest)):
        result.append(((first,),)+blocks)
        for i in range(len(blocks)):
            result.append(blocks[:i]+((first,)+blocks[i],)+blocks[i+1:])
    return tuple(result)


def block_log(moments, m):
    return sum((-1)**(len(p)-1)*factorial(len(p)-1)*
               prod(moments[sum(1 << i for i in block)] for block in p)
               for p in partitions(tuple(range(m))))


def physical(height, edges, v):
    """Sum original spins with longitudinal Boltzmann factors, no interval cumulants."""
    n = 1+max(max(e) for e in edges)
    times = range(height)
    vertical = [3 << (x*height+k) for x in range(n) for k in range(height-1)]
    transverse = [[(1 << (x*height+k)) | (1 << (y*height+k)) for k in times]
                  for x,y in edges]
    m = len(edges)
    raw = [0]*(1 << m)
    plus,minus = v.denominator+v.numerator,v.denominator-v.numerator
    vertical_weights = [minus**k*plus**(len(vertical)-k) for k in range(len(vertical)+1)]
    for spins in range(1 << (n*height)):
        odd = lambda bond: (spins & bond).bit_count()%2
        vs = vertical_weights[sum(map(odd,vertical))]
        weighted = [vs]
        for strip in transverse:
            signed_sum = height - 2*sum(map(odd,strip))
            # Second elementary symmetric polynomial of the physical bond signs.
            pair_sum = (signed_sum**2-height)//2
            weighted += [pair_sum*y for y in weighted]
        for k,x in enumerate(weighted):
            raw[k] += x
    den = (1 << (n*height))*v.denominator**len(vertical)
    assert raw[0] == den
    return block_log([F(x,den) for x in raw],m)


def local_cumulant(intervals, v):
    return sum((-1)**(len(p)-1)*factorial(len(p)-1)*
               v**sum(reduce(xor,block).bit_count() for block in p)
               for p in partitions(tuple(intervals)))


def factorized(height, edges, v):
    incident = [[i for i,e in enumerate(edges) if x in e]
                for x in range(1+max(max(e) for e in edges))]
    ints = [((1 << (end-start))-1) << start for start,end in combinations(range(height),2)]
    values = cache(lambda a: local_cumulant(a,v))
    return sum(prod(values(tuple(selected[i] for i in inc)) for inc in incident)
               for selected in product(ints,repeat=len(edges)))


def anchored_pressure(edges, u):
    """Exact infinite-height interval sum by weak orders of labeled endpoints.

    Each move starts or ends any nonempty subset simultaneously. States with
    an uncovered internal time gap can be discarded before expanding cumulants.
    """
    m = len(edges)
    full = (1 << m)-1
    incident = [tuple(i for i,e in enumerate(edges) if x in e)
                for x in range(1+max(max(e) for e in edges))]
    total = u*0
    for local in product(*(partitions(inc) for inc in incident)):
        sign = prod((-1)**(len(p)-1)*factorial(len(p)-1) for p in local)
        groups = [sum(1 << i for i in block) for p in local for block in p]
        gaps = {}
        for active in range(1,full+1):
            odd = sum((active&b).bit_count()%2 for b in groups)
            assert 2 <= odd <= 2*m and odd%2 == 0
            z = u**(odd//2)
            gaps[active] = z/(1-z)

        @cache
        def advance(active, done):
            if done == full:
                return 1
            if not active and done:
                return 0
            unused = full ^ (done | active)
            pending = full ^ done
            choice = pending
            result = 0
            while choice:
                starts, ends = choice & unused, choice & active
                result += advance((active ^ ends) | starts,done | ends)
                choice = (choice-1)&pending
            return result*gaps[active] if active else result

        total += sign*advance(0,0)
        advance.cache_clear()
    return total


if __name__ == "__main__":
    cases = [(4,[(0,1),(1,2)],F(2,5)),
             (3,[(0,1),(0,2),(0,3)],F(-2,5)),
             (2,[(0,1),(0,2),(0,3),(0,4)],F(1,3)),
             (2,[(0,1),(0,2),(0,3),(1,4),(1,5)],F(-2,5)),
             (3,[(0,1),(0,2),(0,3),(3,4)],F(1,3))]
    for h,tree,v in cases:
        x = physical(h,tree,v)
        y = factorized(h,tree,v)
        assert x == y and x, (h,tree,x,y)
        print(h,tree,v,x)
    import networkx as nx
    import sympy as sp
    from Support141 import pressure, u
    for tree in [[(0,1)],[(0,1),(1,2)],[(0,1),(0,2),(0,3)],
                 [(0,1),(1,2),(2,3),(3,4)],[(0,1),(0,2),(0,3),(3,4)],
                 [(0,1),(0,2),(0,3),(0,4)]]:
        g = nx.Graph()
        g.add_edges_from(tree,m=2)
        calculated = anchored_pressure(tree,u)
        assert calculated == pressure(g)
        print("Infinite-height coefficient",tree,sp.factor(calculated.as_expr()))
