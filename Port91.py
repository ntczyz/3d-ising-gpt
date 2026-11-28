"""Unordered triples of disjoint monotone paths between body diagonal ports."""
from collections import defaultdict
from itertools import product
from math import factorial
from fractions import Fraction


def port_count(d):
    start=tuple(sorted([(1,0,0),(0,1,0),(0,0,1)]))
    end=tuple(sorted(tuple(d-i for i in p) for p in start))
    table={start:1}
    def successors(p):
        return [tuple(u+(j==k) for j,u in enumerate(p)) for k in range(3) if p[k]<d]
    for _ in range(3*d-2):
        new=defaultdict(int)
        for triple,count in table.items():
            for nexts in product(*(successors(p) for p in triple)):
                if len(set(nexts))==3:
                    new[tuple(sorted(nexts))]+=count
        table=new
    return table[end]


def row(d,n):
    b=factorial(3*d-2)//(factorial(d)*factorial(d-1)**2)
    r=Fraction(d-1,d)
    return [r**3,r,1,Fraction(n,b**3)]


if __name__=="__main__":
    from sympy import Matrix
    values=[port_count(d) for d in range(1,5)]
    print(values)
    print(Matrix([row(d,n) for d,n in enumerate(values,1)]).det())
