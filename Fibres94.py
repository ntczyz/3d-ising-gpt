"""Exact small-torus tables for every number of dyadic dilations."""
from itertools import combinations, product
from collections import defaultdict
from Laurent92 import STEPS


def table(n):
    def horizontal(mask):
        result=0
        while mask:
            bit=mask & -mask
            i,j=divmod(bit.bit_length()-1,n)
            for a,b in ((i+1,j),(i-1,j),(i,j+1),(i,j-1)):
                result ^= 1 << ((a%n)*n+b%n)
            mask ^= bit
        return result
    values={}
    for i,j in product(range(n),repeat=2):
        u,v=1<<(n*i+j),0
        for k in range(n):
            values[i,j,k]=u | v<<(n*n)
            u,v=v,u^horizontal(v)
    return values


def classify(n,saturated):
    data=table(n)
    allbits=(1<<(2*n*n))-1
    def canon(x): return min(x,x^allbits) if saturated else x
    keys=list(data)
    col=[canon(data[p]) for p in keys]
    # The canonical projection is linear: clear the chosen highest bit.
    pairs=defaultdict(list)
    for i,j in combinations(range(1,len(keys)),2):
        pairs[col[0]^col[i]^col[j]].append((i,j))
    actual=set()
    for i,j,k in combinations(range(1,len(keys)),3):
        for a,b in pairs.get(col[i]^col[j]^col[k],()):
            if b<i: actual.add(frozenset(keys[h] for h in (0,a,b,i,j,k)))
    predicted=set()
    r=1
    while r<n//2:
        for v in STEPS:
            predicted.add(frozenset(tuple(r*(s-t)%n for s,t in zip(w,v)) for w in STEPS))
        r*=2
    print(n,saturated,len(actual),len(predicted),len(actual-predicted))
    assert actual==predicted


if __name__=="__main__":
    for n in (4,8):
        classify(n,True)
