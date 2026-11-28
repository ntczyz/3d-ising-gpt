"""Six distinct perturbed cubic bonds: exact bounded motifs up to translation."""
from collections import Counter
from itertools import permutations, product
from math import prod
from Laurent92 import STEPS, shift, moment

O=(0,0,0)
def dist(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))

def shell(r,c=O):
    return [shift(c,tuple(r*t for t in v)) for v in STEPS]

def matches(points):
    if not points:
        yield []
        return
    a,*rest=points
    for i,b in enumerate(rest):
        for tail in matches(rest[:i]+rest[i+1:]):
            yield [(a,b)]+tail

def motifs(directions=False):
    found={}
    def record(edges,kind):
        pairs={tuple(sorted(e)) for e in edges}
        if len(pairs)!=6: return
        floor=tuple(min(v[i] for v,w in pairs) for i in range(3))
        key=tuple(sorted((tuple(x-y for x,y in zip(a,floor)),
                          next(i for i in range(3) if a[i]!=b[i])) for a,b in pairs))
        if key in found:
            assert found[key][0]==kind
            return
        src=set()
        for e in pairs: src.symmetric_difference_update(e)
        sign=moment(src)
        assert sign in (-1,1)
        extent=tuple(max(a[i] for a,_ in key) for i in range(3))
        found[key]=(kind,sign,extent)

    def walks(path):
        if len(path)==6:
            if dist(path[-1],O)==1: record(zip(path,path[1:]+[O]),"cycle")
            return
        for p in shell(1,path[-1]):
            if p not in path: walks(path+[p])
    walks([O])
    for matching in matches(shell(1)):
        mids=[[p for p in shell(1,a) if dist(p,b)==1] for a,b in matching]
        for choice in product(*mids):
            record([e for (a,b),c in zip(matching,choice)
                    for e in ((a,c),(c,b))],"one shell")
    for r,s in product((1,2),repeat=2):
        for c in product(range(-1,2),repeat=3):
            if max(map(abs,c))+abs(r-s)>1: continue
            if (sum(c)+s-r)%2==0: continue
            left=shell(r)
            for right in permutations(shell(s,c)):
                edges=list(zip(left,right))
                if all(dist(a,b)==1 for a,b in edges): record(edges,"two shells")
    if directions:
        counts=Counter()
        for key,(_,sign,_) in found.items():
            powers=tuple(sum(a==j for _,a in key) for j in range(3))
            counts[powers]+=sign
        return counts
    return Counter(found.values())


def sixth(n,small):
    local=sum(count*sgn*prod(max(0,n-s) for s in extent)
              for (_,sgn,extent),count in small.items())
    r=4
    distant=0
    while 2*r<n:
        distant+=3*(n-2*r)**3
        r*=2
    return local-distant


if __name__=="__main__":
    small=motifs()
    print(sum(small.values()),"bounded translation classes")
    print(Counter({kind:sum(c*s for (k,s,_),c in small.items() if k==kind)
                   for kind in ("cycle","one shell","two shells")}))
    for n in (2,3,4,6,16,64,256,1024):
        print(n,sixth(n,small),sixth(n,small)/n**3)
