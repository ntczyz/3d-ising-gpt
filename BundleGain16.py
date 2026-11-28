"""Certified pressure increment from the 4+8 and 6+6 point contacts."""
from itertools import combinations
from mpmath import iv
from ShapeGain11 import rooted, catalogue, origin, extended

def counts():
    shapes = catalogue()
    def simple(k):
        return [sites for edges in shapes if len(edges) == k
                and len({p for e in edges for p in e}) == k for sites in rooted(edges)]
    squares, hexagons, octagons = map(simple, (4, 6, 8))
    return (sum(a & b == {origin} for a in squares for b in octagons),
            sum(a & b == {origin} for a,b in combinations(hexagons, 2)))

if __name__ == '__main__':
    polygons = dict(zip(range(4,34,2), [3,22,207,2412,31754,452640,6840774,108088232,
        1768560270,29764630632,512705615350,9005206632672,
        160810554015408,2912940755956084,53424552150523386]))
    types = counts()
    n = sum(types)
    _, old = extended(polygons, 576)
    k = iv.mpf('0.221654626')
    q = iv.exp(2*k)
    t = (q-1)/(q+1)
    penalty = sum((7*j*m + 2*int(j in (4,6,8)))*iv.log(1+t**j)
                  for j,m in polygons.items())
    penalty += 2310*iv.log(1+t**8) + 57024*iv.log(1+t**10)
    penalty += iv.mpf(121*n)/2*iv.log(1+t**12)
    gain = n*iv.log(1+t**12*iv.exp(-penalty))
    print(types, gain, old+gain)
