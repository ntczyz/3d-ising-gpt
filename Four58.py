from itertools import product,combinations
from collections import Counter
dirs=[p for p in product((-1,0,1),repeat=3) if sum(map(abs,p))==1]
def nbr(p):return [tuple(a+b for a,b in zip(p,d)) for d in dirs]
def retained(p):return (p[0]+2*p[1]+3*p[2])%7==0
def owner(p):
    v=[q for q in nbr(p) if retained(q)]
    assert len(v)==1
    return v[0]
def catalogue():
    zero=(0,0,0);stars=Counter()
    for c in product(range(-2,3),repeat=3):
        if retained(c) or sum(map(abs,c))>2:continue
        for arms in combinations([p for p in nbr(c) if not retained(p)],3):
            q=tuple(sorted(map(owner,(c,*arms))))
            if len(set(q))==4 and zero in q:stars[q]+=1
    return stars
if __name__=='__main__':
    s=catalogue()
    print(Counter(s.values()))
    for k in sorted(set(s.values())):
        print(k,next(q for q in s if s[q]==k))

def leading(k):
    """Translation classes with k trivalent hidden vertices in the minimal tree."""
    totals=Counter()
    for r in range(1,7):
        for axis in range(1 if k==1 else 3):
            core=[tuple(r*(j==0)+i*(j==axis) for j in range(3)) for i in range(k)]
            if any(map(retained,core)):continue
            choices=[]
            for p in core:
                ins=[v for v in nbr(p) if v in core]
                choices.append(list(combinations([v for v in nbr(p) if v not in core and not retained(v)],3-len(ins))))
            for arms in product(*choices):
                points=core+[s for a in arms for s in a]
                q=sorted(map(owner,points))
                if len(set(q))!=len(q):continue
                key=tuple(tuple(a-b for a,b in zip(p,q[0])) for p in q)
                totals[key]+=1
    return totals
if __name__=='__main__':
    for k in range(1,8):
        d=leading(k)
        print('order',4*k+3,'body',2*k+2,'multiplicities',sorted(Counter(d.values()).items()))
def patch_check():
    from fractions import Fraction as Q
    from math import prod
    q=next(iter(catalogue()))
    nodes=set(q)
    for c in product(range(-2,3),repeat=3):
        if retained(c):continue
        for arms in combinations([v for v in nbr(c) if not retained(v)],3):
            branch=(c,*arms)
            if tuple(sorted(map(owner,branch)))==q:nodes.update(branch)
    hidden=sorted(nodes-set(q));pts=[*q,*hidden]
    edges=[(i,j) for i,j in combinations(range(len(pts)),2) if pts[i] in nbr(pts[j])]
    # Every internal bond has the same Ising coupling. Free boundary on this induced patch.
    from sympy import Poly,symbols
    r=symbols("r")
    P=M=Poly(1,r)
    for terminal in product((-1,1),repeat=4):
        counts=Counter()
        for u in product((-1,1),repeat=len(hidden)):
            spins=terminal+u
            counts[sum(spins[i]==spins[j] for i,j in edges)]+=1
        term=Poly.from_dict({(k,):v for k,v in counts.items()},r)
        if prod(terminal)==1:P*=term
        else:M*=term
    # Every positive coefficient in (r-1) after the seventh proves strict negativity at K>0.
    d=(M-P).shift(1)
    assert all(d.nth(i)==0 for i in range(7)) and all(d.nth(i)>0 for i in range(7,d.degree()+1))
    print('patch',len(pts),len(edges),'positive coefficients degrees 7..',d.degree())
    assert M.eval(1)==P.eval(1)==64**8
    assert -d.nth(7)*2**7==16*(-8)*M.eval(1)
    return Q(int(P.eval(2)),int(M.eval(2)))
if __name__=='__main__':print('finite temperature ratio',patch_check())
