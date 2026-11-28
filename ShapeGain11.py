"""Use the shape catalogue to add square/hexagon point contacts to the lower bound."""
from mpmath import iv
from SmallEvenShapes import catalogue, norm, origin
from PolygonAudit import audit, pressure_bound

def rooted(shape):
    sites={v for e in shape for v in e}
    for p in sites:
        yield frozenset(tuple(x-y for x,y in zip(q,p)) for q in sites)

def contact_count():
    # Keep edges, since several hexagons can have the same occupied site set.
    shapes=catalogue()
    sq=[s for edges in shapes if len(edges)==4 for s in rooted(edges)]
    he=[s for edges in shapes if len(edges)==6 for s in rooted(edges)]
    assert (len(sq),len(he))==(12,132)
    return sum(a & b == {origin} for a in sq for b in he)

def other_ten():
    shapes=catalogue()
    def rooted_edges(k):
        for s in shapes:
            if len(s)!=k:
                continue
            for p in {v for e in s for v in e}:
                yield frozenset(tuple(tuple(x-y for x,y in zip(v,p)) for v in e) for e in s)
    squares,hexagons=list(rooted_edges(4)),list(rooted_edges(6))
    mixed={norm(a|b) for a in squares for b in hexagons if a.isdisjoint(b)}
    return sum(len({p for e in s for p in e})==8 for s in mixed),len(mixed)

def extended(polygons,n):
    old=pressure_bound(polygons,contact=True)
    K=iv.mpf('0.221654626')
    q=iv.exp(2*K)
    t=(q-1)/(q+1)
    penalty=sum((iv.mpf(17*j*m)/3+int(j in (4,6)))*iv.log(1+t**j)
                for j,m in polygons.items())
    penalty+=1890*iv.log(1+t**8)+iv.mpf(81*n)/2*iv.log(1+t**10)
    gain=n*iv.log(1+t**10*iv.exp(-penalty))
    return gain,old+gain

if __name__=='__main__':
    n=contact_count()
    assert n==576
    assert other_ten()==(12,588)
    print('point-contact embeddings/site:',n)
    polygons=audit(18)
    print('local enumeration: gain and lower bound:',*extended(polygons,n))
    # Clisby-Liang-Slade, https://personal.math.ubc.ca/~slade/lacecounts/numbers/poly_d3.txt
    polygons.update({20:1768560270,22:29764630632,24:512705615350,26:9005206632672,
                     28:160810554015408,30:2912940755956084,32:53424552150523386})
    print('including published counts: gain and lower bound:',*extended(polygons,n))
