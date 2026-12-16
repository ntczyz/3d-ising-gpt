"""First omitted term when the length of a high-sector run is capped."""
from functools import cache
from itertools import combinations,product
from math import comb
from pathlib import Path
from fractions import Fraction as F
import json
from Orbit190 import canon
from CheckOrbit190 import save

def animals(n,cap):
    directions=[tuple(q if j==i else 0 for j in range(n)) for i in range(n) for q in (-1,1)]
    D=2*n
    @cache
    def nb(x):
        return frozenset(tuple(a+b for a,b in zip(x,y)) for y in directions)
    def reduced(pts):
        return tuple(v+(0,)*(n-len(v)) for v in canon(tuple(sorted(pts))))
    @cache
    def one(X):
        n0,n1,n2,n3=H=[nb(x) for x in X]
        p=sum(len(a&b) for a,b in combinations(H,2))
        t=sum(len(a&b&c) for a,b,c in combinations(H,3))
        u=len(n0&n1&n2&n3)
        v=len(n0&n1)*len(n2&n3)+len(n0&n2)*len(n1&n3)+len(n0&n3)*len(n1&n2)
        return D**4-D**2*p+2*D*t+v-6*u
    @cache
    def rec(X,r):
        if not r:return 1
        if r==1:return one(X)
        if r==2:return sum(one(tuple(sorted(Y))) for Y in product(*(nb(x) for x in X))
                           if len(set(Y))==4)
        return sum(rec(reduced(Y),r-1) for Y in product(*(nb(x) for x in X)) if len(set(Y))==4)
    roots=[reduced(B+(directions[0],)) for B in combinations(directions[1:],3)]
    assert all(one(X)==sum(len(set(Y))==4 for Y in product(*(nb(x) for x in X))) for X in set(roots))
    rows=[]
    for r in range(cap):
        t=2*sum(rec(X,r) for X in roots)
        assert 2*comb(D-1,3)*D**r<=t<=2*comb(D-1,3)*D**(4*r)
        rows.append(t)
        print(n,4*r+3,t,flush=True)
    for f in [one,nb,rec]:f.cache_clear()
    return rows
def mass(t):
    def h(j):return ((1+t)**j-(1-t)**j)/((1+t)**j+(1-t)**j)
    return 6*(h(6)+4*h(4)+5*h(2))/32
def test():
    rows={2:animals(2,4),3:animals(3,4)}
    diff=[x-2*y for x,y in zip(rows[3],rows[2])]
    assert all(x>=16*6**r for r,x in enumerate(diff))
    data=json.loads(Path('TransferLong190.json').read_bytes())
    for n in rows:
        z=data[str(n)]
        for r in range(3):
            full=z['None']['answer']
            cut=z[str(r)]['answer']
            k=2*r+1
            assert all(full[i]==cut[i] for i in range(k))
            assert full[k]-cut[k]==rows[n][r]
    lo=F(19459556,10**8);hi=lo+F(1,10**8)
    assert mass(lo)<1<mass(hi)
    tests={str(t):str(mass(t)) for t in (F(1,6),F(594,3125),lo,hi,F(1,5),F(109,500))}
    save('Avoid',dict(first_omitted=rows,mixed=diff,six_alpha=tests))
if __name__=='__main__':test()
