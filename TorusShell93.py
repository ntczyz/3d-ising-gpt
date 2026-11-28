"""All single-color weight-six words containing the origin on a real cubic torus."""
from collections import defaultdict
from itertools import combinations
from Gauss92 import cubic
from Laurent92 import STEPS


def origin_words(L):
    sites,_,black,_,rows=cubic((L,)*3)
    piv={}
    for v in range(len(black)):
        row=sum(1<<i for i,b in enumerate(rows) if (b>>v)&1)
        while row and row.bit_length() in piv:
            row^=piv[row.bit_length()]
        if row: piv[row.bit_length()]=row
    col=[]
    for i in range(len(black)):
        x=1<<i
        for p in sorted(piv,reverse=True):
            if x>>(p-1)&1: x^=piv[p]
        col.append(x)
    point=[sites[b] for b in black]
    pairs=defaultdict(list)
    for i,j in combinations(range(1,len(black)),2):
        pairs[col[0]^col[i]^col[j]].append((i,j))
    found=set()
    for k,h,t in combinations(range(1,len(black)),3):
        for i,j in pairs.get(col[k]^col[h]^col[t],()):
            if j<k: found.add(frozenset(point[a] for a in (0,i,j,k,h,t)))
    known=set()
    r=1
    while 2*r<L:
        for v in STEPS:
            known.add(frozenset(tuple(r*(i-j)%L for i,j in zip(w,v)) for w in STEPS))
        r*=2
    assert known<=found
    print("L, all, ordinary shells, extra:",L,len(found),len(known),len(found-known))
    if found-known: print("example",sorted(min(tuple(sorted(w)) for w in found-known)))
    return found


if __name__=="__main__":
    for L in (4,8): origin_words(L)
