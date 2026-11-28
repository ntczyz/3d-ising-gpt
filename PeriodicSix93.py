"""Exact homogeneous-temperature sixth coefficient on the full 4 and 8 tori."""
from itertools import product
from fractions import Fraction
from Gauss92 import cubic,source_summer
from Motifs93 import matches
from Laurent92 import STEPS
from TorusShell93 import origin_words


def periodic(L, words=None):
    N=L**3
    sites,_,black,white,rows=cubic((L,)*3)
    ids={p:i for i,p in enumerate(sites)}
    neigh=[[ids[tuple((x+y)%L for x,y in zip(p,v))] for v in STEPS] for p in sites]
    ib={v:i for i,v in enumerate(black)}
    iw={v:i for i,v in enumerate(white)}
    _,total=source_summer(rows)
    norm=total()
    root=0
    def walk(path):
        if len(path)==6: return int(root in neigh[path[-1]])
        return sum(walk(path+[q]) for q in neigh[path[-1]] if q not in path)
    cycles=Fraction(N*walk([root]),12)
    if words is None: words=origin_words(L)
    whiteMasks={sum(1<<iw[ids[tuple((a+b)%L for a,b in zip(s,sites[v]))]] for s in word)
                for word in words for v in white}
    single=double=0
    for word in words:
        w=sorted(ids[p] for p in word)
        p=sum(1<<ib[v] for v in w)
        joins=set()
        for pairs in matches(w):
            for mid in product(*(set(neigh[a])&set(neigh[b]) for a,b in pairs)):
                edges=frozenset((v,c) for (a,b),c in zip(pairs,mid) for v in (a,b))
                if len(edges)==6: joins.add(edges)
        single+=(total(p,0)//norm)*len(joins)
        allowed=[[1<<iw[v] for v in neigh[a]] for a in w]
        for a,b,c,d,e,f in product(*allowed):
            q=a|b|c|d|e|f
            if q in whiteMasks: double+=total(p,q)//norm
    single=Fraction(N*single,6)
    double=Fraction(N*double,12)
    print("cycles, single, double, total/N",cycles,single,double,(cycles+single+double)/N)
    return cycles+single+double


if __name__=="__main__":
    for L in (4,8): periodic(L)
