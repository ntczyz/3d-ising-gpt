"""Permutation, color-exchange and flip quotient of K4,4 times a path."""
from fractions import Fraction
from decimal import Decimal, localcontext

def rep(s):
    i, j = (s&15).bit_count(), (s>>4).bit_count()
    return min((i,j),(j,i),(4-i,4-j),(4-j,4-i))

def matrix(a,b):
    reps = sorted(set(map(rep,range(256))))
    result = []
    for i,j in reps:
        s = (1<<i)-1 + (((1<<j)-1)<<4)
        row = [0]*len(reps)
        for t in range(256):
            k,l = (t&15).bit_count(), (t>>4).bit_count()
            broken = (s^t).bit_count() + k*(4-l) + l*(4-k)
            row[reps.index(rep(t))] += a**broken * b**(24-broken)
        result.append(row)
    return result

if __name__=='__main__':
    a,b = 9,14
    m = matrix(a,b)
    v = [1]*len(m)
    for _ in range(32):
        w = [sum(x*y for x,y in zip(row,v)) for row in m]
        ratios = [Fraction(x,b**24*y) for x,y in zip(w,v)]
        v = w
    lo,hi=min(ratios),max(ratios)
    with localcontext() as ctx:
        ctx.prec = 30
        print('root brackets',*[Decimal(x.numerator)/Decimal(x.denominator) for x in (lo,hi)])
    assert hi < Fraction(10000,1)
