"""Checks on pinned subgraphs of the cubic lattice with exterior spins fixed plus.
The signed numerator is compared at every bivariate coefficient to a separate
two-colour edge expansion. The path formulas are tested before and after division.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import product
from math import comb


def vertices(dim):
    return list(product(*(range(n) for n in dim)))


def distance(a,b):
    return sum(abs(s-t) for s,t in zip(a,b))


def add(p, q, factor=1):
    ret = Counter(p)
    for key,n in q.items():
        ret[key] += factor*n
    return Counter({k:n for k,n in ret.items() if n})


def mul(p,q,top=None):
    ret = Counter()
    for (i,a),n in p.items():
        for (j,b),m in q.items():
            if top is None or i+j <= top:
                ret[i+j,a+b] += n*m
    return add(ret,{})


def power(y,a,b,c):
    return Counter({(y,a+j):c*(-1)**j*comb(b,j) for j in range(b+1) if c})


def submask(m):
    i=m
    while True:
        yield i
        if not i:break
        i=(i-1)&m


def check(dim,root,extra,blocks=(),full=True):
    V=[v for v in vertices(dim) if v not in blocks]
    n=len(V)
    allv=(1<<n)-1
    i=V.index(root)
    T=sum(1<<V.index(q) for q in extra)
    edges=[(j,k) for j in range(n) for k in range(j) if distance(V[j],V[k])==1]
    mask=[(1<<j)|(1<<k) for j,k in edges]
    neigh=[set() for _ in V]
    for j,k in edges:
        neigh[j].add(k)
        neigh[k].add(j)

    def cut(A):
        return 3*A.bit_count()-sum(A&e==e for e in mask)

    def W(pin):
        return Counter((A.bit_count(),cut(A)) for A in submask(allv^pin))
    a,b,c,d=map(W,(0,T,1<<i,T|(1<<i)))
    numerator=add(mul(a,d),mul(c,b),-1)
    denominator=mul(a,b)
    if full:
        fk=Counter()
        # Fix common negative sites C and disagreement sites H. Each active bond
        # constrains two colours to agree. A free component has two choices.
        terms=0
        for C in submask(allv^T):
            for H in submask(allv^C):
                if not (H>>i&1 and T&H):continue
                bonds=[(s,t) for (s,t),m in zip(edges,mask) if H&m==m]
                for F in range(1<<len(bonds)):
                    groups={1<<j for j in range(n) if H>>j&1}
                    for k,(s,t) in enumerate(bonds):
                        if F>>k&1:
                            z=[g for g in groups if g&((1<<s)|(1<<t))]
                            groups.difference_update(z)
                            groups.add(sum(z))
                    if not any(g&(1<<i) and g&T for g in groups):continue
                    free=sum(not (T&g) for g in groups)
                    activity=2*C.bit_count()+H.bit_count()
                    weight=cut(C)+cut(C|H)+len(bonds)-F.bit_count()
                    for j in range(F.bit_count()+1):
                        fk[activity,weight+j]+=(1<<free)*comb(F.bit_count(),j)*(-1)**j
                    terms+=1
        assert numerator==add(fk,{}), (V,blocks,extra,add(fk,numerator,-1))
    q=deque([[i]])
    paths=[]
    dist=None
    while q:
        path=q.popleft()
        if dist is not None and len(path)-1>dist:break
        if T>>path[-1]&1:
            paths.append(path)
            dist=len(path)-1
        else:
            q.extend(path+[j] for j in neigh[path[-1]] if j not in path)
    if dist is None:
        assert not numerator
        print(dim,"separated, numerator zero")
        return
    d=dist
    expected=power(d+1,2*d+3,d,len(paths))
    assert expected=={z:k for z,k in numerator.items() if z[0]<=d+1}
    tips=0
    if len(extra)==1:
        correction=Counter()
        for path in paths:
            deg=sum(len(neigh[k]) for k in path)-2*d
            incidence=[len(neigh[v].intersection(path)) for v in range(n) if v not in path]
            assert sum(incidence)==deg and max(incidence,default=0)<=2
            turns=incidence.count(2)
            tips+=turns
            correction=add(correction,power(1,3,0,-(2*d+1)))
            correction=add(correction,power(1,2,1,deg))
            correction=add(correction,power(1,1,2,Q(turns,2)))
        first=power(d+1,2*d+3,d,1)
        got=add(numerator,mul(denominator,expected),-1)
        term={z:k for z,k in got.items() if z[0]==d+2}
        assert term==mul(first,correction), (term,mul(first,correction))
    print(dim,"old",blocks,"added",extra,"d",d,"paths",len(paths),
          "twice alternate squares",tips,"all positive terms",terms if full else "head only")


if __name__ == "__main__":
    o=(0,0,0)
    for d in (1,2,3,4,7,11):
        check((d+1,1,1),o,[(d,0,0)],full=d<=4)
    check((2,2,1),o,[(1,1,0)])
    check((2,2,2),o,[(1,1,1)])
    check((2,2,2),o,[(1,1,1)],[(0,1,0)])
    check((2,2,2),o,[(1,1,0),(1,0,1)])
    check((3,2,1),o,[(2,0,0)],[(1,0,0)])
    check((3,2,1),o,[(2,0,0)],[(1,0,0),(1,1,0)])
    check((3,2,2),o,[(2,1,1)],full=False)
    print("All requested bivariate coefficient equalities verified.")
