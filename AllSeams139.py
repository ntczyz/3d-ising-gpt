"""Verify the complete transverse quartic from open 3D boxes, with no seam filtering."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product


@cache
def box(a, b, c):
    hmax, vmax = 4, 10
    edges = [((1 << i) | (1 << (i+1))) for i in range(a*b) if (i+1) % a]
    edges += [((1 << i) | (1 << (i+a))) for i in range(a*(b-1))]
    states = {(0, 0, 0): 1}
    for z in range(c):
        for edge in edges:
            updated = defaultdict(int, states)
            for (mask,h,v), ways in states.items():
                if h < hmax:
                    updated[mask ^ edge,h+1,v] += ways
            states = updated
        if z+1 < c:
            states = {(mask,h,v+mask.bit_count()): ways for (mask,h,v),ways in states.items()
                      if v+mask.bit_count() <= vmax}
    unit = {(h,v):ways for (mask,h,v),ways in states.items() if not mask}
    # Every nontrivial closed graph uses at least two horizontal edges.
    return [Fraction(unit.get((4,v),0)) -
            Fraction(sum(unit.get((2,i),0)*unit.get((2,v-i),0) for i in range(v+1)),2)
            for v in range(vmax+1)]


def bulk(j):
    return sum((-1)**(i+k+l)*box(3-i,3-k,j+1-l)[2*j]
               for i,k,l in product(range(2), repeat=3))


if __name__ == "__main__":
    actual = [bulk(j) for j in range(6)]
    assert actual == [1] + [15*j*j+3 for j in range(1,6)]
    print("Complete open-box mixed differences:", list(map(int,actual)))
