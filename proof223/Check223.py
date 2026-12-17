"""Integer Boltzmann sums. No induction on the support of fields.
For an edge weight w, equal spins contribute w, opposite spins 1.
The site pair (a,b) gives h = log(a/b)/2 with spin weights a,b.
We use a*b fixed to compare literal partition functions.
"""
from itertools import combinations, product
from fractions import Fraction as Q
from collections import Counter

def matrix(n,bonds,field):
    Z=0
    s=[0]*n
    B=[[0]*n for _ in s]
    for t in product((-1,1),repeat=n):
        w=1
        for x,y,v in bonds:
            if t[x]==t[y]:
                w*=v
        for (a,b),p in zip(field,t):
            w*=a if p>0 else b
        Z+=w
        for i,x in enumerate(t):
            s[i]+=x*w
            for j,y in enumerate(t):
                B[i][j]+=x*y*w
    return Z,[[Z*B[i][j]-a*b for j,b in enumerate(s)] for i,a in enumerate(s)]

def compare(hi,lo):
    z,A=hi
    w,B=lo
    assert z>=w
    D=[[b*z*z-a*w*w for a,b in zip(X,Y)] for X,Y in zip(A,B)]
    rank=0
    while D:
        pivot=D[0][0]
        assert pivot>=0
        if not pivot:
            assert not any(D[0])
            D=[row[1:] for row in D[1:]]
        else:
            rank+=1
            D=[[x-Q(row[0]*y,pivot) for x,y in zip(row[1:],D[0][1:])] for row in D[1:]]
    return rank

def exercise(n,bonds,h,g_options):
    H=matrix(n,bonds,h)
    counts=Counter()
    for g in g_options:
        assert all(a*b==c*d and a>=max(c,d) for (a,b),(c,d) in zip(h,g))
        counts[compare(H,matrix(n,bonds,g))]+=1
    return counts

def main():
    a,b,c=(4,1),(2,2),(1,4)
    small=Counter()
    pairs=list(combinations(range(4),2))
    for choices in product((1,2),repeat=6):
        edges=[(*uv,v) for uv,v in zip(pairs,choices)]
        small.update(exercise(4,edges,[a]*4,product([a,b,c],repeat=4)))
    print('all labelled four-site simple graphs, coupling log(2)/2, three competing values per field')
    print('exact comparisons',sum(small.values()),'ranks',sorted(small.items()))
    cube=[(i,j,2+(i+j)%3) for i,j in combinations(range(8),2) if (i^j) in (1,2,4)]
    A,B,C,D,E=(16,1),(8,2),(4,4),(2,8),(1,16)
    counts=exercise(8,cube,[A,B,B,C,C,B,B,A],
        product([A,B,E],[B,D],[B,D],[C],[C],[B,D],[B,D],[E,A,B]))
    print('cube, three bond strengths and signed fields, exact comparisons',
          sum(counts.values()),'ranks',sorted(counts.items()))
    first=exercise(8,cube,[A]+[C]*7,[[C]*8])
    assert first=={1:1}
    print('a single applied field vs zero, exact ranks',sorted(first.items()))
    # Limits of two tempting generalisations.
    Zp,P=matrix(2,[(0,1,2)],[a,a])
    Zn,N=matrix(2,[(0,1,2)],[a,c])
    assert Q(N[0][0],Zn**2)>Q(P[0][0],Zp**2)
    print('absolute dominance alone, sign reversed on site two, variances',
          Q(N[0][0],Zn**2),'>',Q(P[0][0],Zp**2))
    # J=h=log(2)/2. Probability of both plus is 8/(8+2+2+2).
    p0=Q(1,3); p1=Q(4,7)
    assert p0*(1-p0)<p1*(1-p1)
    print('nonlinear indicator, both +, variances',p1*(1-p1),'>',p0*(1-p0))
if __name__=='__main__':
    main()
