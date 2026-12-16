"""Free boxes. Compare the integral shared-index tensor against the original
Ising graph and verify all cut dimensions. Binary matrices are packed as ints.
"""
from math import prod
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import json,sys
root=Path(__file__).resolve().parent

def rank(rows):
    piv={}
    for v in rows:
        while v:
            k=v.bit_length()-1
            if k in piv:v^=piv[k]
            else:piv[k]=v;break
    return len(piv)

def box(a):
    loc=list(product(*(range(c+1) for c in a)))
    ind={v:i for i,v in enumerate(loc)}
    bundles=[]
    for i in range(len(a)):
        rows=[];dst=[]
        for p in loc:
            if p[i]==0:continue
            b=ind[p];q=ind[p[:i]+(p[i]-1,)+p[i+1:]]
            rows.append((1<<b)|(1<<q))
            dst.append(tuple(ind[s] for s in product(*[
                   (p[j],) if j==i else range(p[j]+1) for j in range(len(a))])))
        bundles.append((rows,dst))
    return loc,bundles

def cover(a):
    loc,bundles=box(a)
    n=len(a);N=len(loc)
    # Each spin is the sum of the labels at its coordinatewise predecessors.
    rows=[sum(1<<i for i,s in enumerate(loc) if all(x<=y for x,y in zip(s,p))) for p in loc]
    assert rank(rows)==N
    kinds=Counter(sum((x>0)<<j for j,x in enumerate(p)) for p in loc)
    for mask,c in kinds.items():
        assert c==prod(x for i,x in enumerate(a) if mask>>i&1)
    for i,(b,dst) in enumerate(bundles):
        shared=set()
        for e,neigh in zip(b,dst):
            x=rows[e.bit_length()-1]^rows[(e&-e).bit_length()-1]
            assert x==sum(1<<j for j in neigh)
            shared.update(neigh)
        assert len(shared)==len(b)==rank(b)
        assert shared=={j for j,p in enumerate(loc) if p[i]}
    cuts=[]
    for mask in range(1,1<<(n-1)):
        sub=[e for i,(b,_) in enumerate(bundles) if mask>>i&1 for e in b]
        oth=[e for i,(b,_) in enumerate(bundles) if not mask>>i&1 for e in b]
        r=rank(sub)+rank(oth)-(N-1)
        j=sum(c for s,c in kinds.items() if s&mask and s&~mask)
        assert r==j==N+1-prod(x+1 for i,x in enumerate(a) if mask>>i&1)-prod(
            x+1 for i,x in enumerate(a) if not mask>>i&1)
        cuts.append(r)
    return dict(extent=a,V=N,cuts=cuts,labels=[kinds[i] for i in range(1,1<<n)],
                triangle_twice=sum(cuts) if n==3 else None)

def hist(columns,w):
    h=[0]*(w+1)
    x=0
    for i in range(1<<len(columns)):
        if i:x^=columns[(i&-i).bit_length()-1]
        h[x.bit_count()]+=1
    return h

def test(a):
    loc,g=box(a)
    edges=[e for b,_ in g for e in b]
    indexes=[s for _,t in g for s in t]
    free=list(range(1,len(loc)))
    pin=[i for i,p in enumerate(loc) if all(p)]
    out=dict(extent=a)
    for label,J in [('free',free),('pin',pin)]:
        W=[sum((1<<i) for i,e in enumerate(edges) if e>>v&1) for v in J]
        V=[sum((1<<i) for i,s in enumerate(indexes) if v in s) for v in J]
        real=hist(W,len(edges));new=hist(V,len(edges))
        assert real==new and sum(new)==1<<len(J)
        out[label]=new # free omits the two choices of global spin
    return out

def build():
    if not __debug__:raise RuntimeError('assertions required')
    boxes=[a for d in range(2,6) for a in product(range(1,4),repeat=d)
           if prod(i+1 for i in a)<=185]+[(k,k,k) for k in (4,5,6,7,8,10)]
    results=[cover(a) for a in boxes]
    tests=[test(a) for a in [(1,1),(2,4),(1,1,1),(2,1,1),(2,2,1),(2,3,1),(1,1,1,1)]]
    print('boxes, cuts',len(results),sum(len(r['cuts']) for r in results),'spin tests',len(tests),
          'L=10 intervals twice cost',results[-1]['triangle_twice'])
    return dict(ranks=results,energy=tests)

def save(name,v):
    p=root/(name+'.json')
    b=(json.dumps(v,indent=1)+'\n').encode()
    if sys.argv[1:]==['--init'] and not p.exists():p.write_bytes(b)
    if b!=p.read_bytes():raise ValueError('changed data '+name)

if __name__=='__main__':save('Grid193',build())
