"""Independent six-bond census by linear syndrome collisions on small boxes."""
from collections import defaultdict
from itertools import combinations,product
from Laurent92 import adjacency,moment,shift
from Motifs93 import motifs,sixth


def direct(n):
    sites=list(product(range(n),repeat=3))
    edges=[(a,shift(a,v)) for a in sites for v in ((1,0,0),(0,1,0),(0,0,1))]
    ids={}
    def residue(edge):
        points=set(edge)
        while points and (z:=max(p[2] for p in points))>=2:
            points^=adjacency({(a,b,c-1) for a,b,c in points if c==z})
        return sum(1 << ids.setdefault(p,len(ids)) for p in points)
    cols=list(map(residue,edges))
    triples=defaultdict(list)
    signed=0
    for i,j,k in combinations(range(len(edges)),3):
        key=cols[i]^cols[j]^cols[k]
        for a,b,c in triples[key]:
            # Each six-subset has exactly one split into the first and last three.
            if c>=i: continue
            source=set()
            for h in (a,b,c,i,j,k): source.symmetric_difference_update(edges[h])
            signed+=moment(source)
        triples[key].append((i,j,k))
    return signed


if __name__=="__main__":
    small=motifs()
    for n in (2,3,4):
        value=direct(n)
        assert value==sixth(n,small)
        print(n,value)
