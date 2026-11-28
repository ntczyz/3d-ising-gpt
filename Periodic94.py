"""Independent complete lifting from period l to 2l for anchored six-site words."""
from collections import defaultdict
from itertools import combinations,product
from Fibres94 import table
from Laurent92 import STEPS
from PeriodicSix93 import periodic
from TorusShell93 import origin_words

O=(0,0,0)

def lift(l,words):
    n=2*l
    col=table(n)
    def fibre(p):
        return [tuple(x+l*y for x,y in zip(p,t)) for t in product(range(2),repeat=3)]
    actual=set()
    for base in words:
        a,b,c,d,e=map(fibre,sorted(base-{O}))
        target=defaultdict(list)
        for i,j in product(a,b):
            target[col[O]^col[i]^col[j]].append((i,j))
        for i,j,k in product(c,d,e):
            for u,v in target.get(col[i]^col[j]^col[k],()):
                actual.add(frozenset((O,u,v,i,j,k)))
    # A zero projection partitions the six sites into three same-residue pairs.
    pairs=defaultdict(list)
    for p in product(range(l),repeat=3):
        if sum(p)%2: continue
        for a,b in combinations(fibre(p),2):
            pairs[col[a]^col[b]].append((a,b))
    for b in fibre(O)[1:]:
        target=col[O]^col[b]
        for s,ls in pairs.items():
            if s>target^s: continue
            for p,q in product(ls,pairs.get(target^s,())):
                word=frozenset((O,b,*p,*q))
                if len(word)==6: actual.add(word)
    expected=set()
    r=1
    while 2*r<n:
        for v in STEPS:
            expected.add(frozenset(tuple(r*(a-b)%n for a,b in zip(w,v)) for w in STEPS))
        r*=2
    assert actual==expected
    print("dyadic period",n,"anchored six-point words",len(actual),flush=True)
    return actual


if __name__=="__main__":
    words=lift(8,origin_words(8))
    assert periodic(16,words)==-39*16**3
    lift(16,words)
