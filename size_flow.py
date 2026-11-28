"""Certified rectangular-strip Perron bounds at rational exp(2K)=a/b.

Use periodic transverse boundaries, counting a period-two pair twice.
Each positive-direction bond contributes one edge per site.
"""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction

import numpy as np


def plane_weights(nx, ny, a, b):
    n = nx*ny
    edges = [(i, (i//ny)*ny+(i+1)%ny) for i in range(n)]
    edges += [(i, (i+ny)%n) for i in range(n)]
    by_count = [a**k * b**(2*n-k) for k in range(2*n+1)]
    return [by_count[sum(((s >> i) ^ (s >> j)) & 1 == 0 for i,j in edges)]
            for s in range(1 << n)]


def apply_transfer(v, weights, n, a, b):
    v = v.copy()
    for j in range(n):
        pair = v.reshape(-1, 2, 1 << j)
        lo, hi = pair[:,0].copy(), pair[:,1].copy()
        pair[:,0], pair[:,1] = a*lo+b*hi, b*lo+a*hi
    return v*weights


def strip_interval(nx, ny, a, b):
    n = nx*ny
    weights = plane_weights(nx, ny, a, b)
    wf = np.array(weights, dtype=float)
    v = np.ones_like(wf)
    for _ in range(300):
        w = apply_transfer(v, wf, n, a, b)
        ratios = w/v
        v = w/w.max()
        if ratios.max()/ratios.min() < 1+1e-13:
            break
    # A floating-point trial only proposes the vector. Check all components
    # again over the integers to obtain rational Collatz-Wielandt bounds.
    trial = [max(1,round(float(x)*2**120)) for x in v]
    image = apply_transfer(np.array(trial,dtype=object), np.array(weights,dtype=object), n, a,b)
    lo = hi = Fraction(image[0],trial[0])
    for y,x in zip(image,trial):
        if y*lo.denominator < x*lo.numerator:
            lo = Fraction(y,x)
        if y*hi.denominator > x*hi.numerator:
            hi = Fraction(y,x)
    # Decimal.ln is correctly rounded to nearest. Enclose each logarithm
    # by one ulp before composing the bounds with directed arithmetic.
    with localcontext() as ctx:
        ctx.prec = 55
        lab = Decimal(a*b).ln()
        out = []
        for lower, q in [(True, lo), (False, hi)]:
            num = Decimal(q.numerator).ln()
            den = Decimal(q.denominator).ln()
            # Subtracting a normalization requires its opposite endpoint.
            ctx.rounding = ROUND_CEILING if lower else ROUND_FLOOR
            norm = 3*(lab.next_plus() if lower else lab.next_minus())/2
            ctx.rounding = ROUND_FLOOR if lower else ROUND_CEILING
            lr = num.next_minus()-den.next_plus() if lower else num.next_plus()-den.next_minus()
            out.append(lr/n-norm)
        return tuple(out)


def mixed_lower(square, first_rect, second_rect, a, b):
    # Bound from b*b*Ubb - a*b*Uab - a*(b-a)*Uac. The upper endpoints
    # multiplied by negative coefficients must be rounded upwards.
    with localcontext() as ctx:
        ctx.prec = 55
        ctx.rounding = ROUND_CEILING
        cost = a*b*first_rect[1]+a*(b-a)*second_rect[1]
        ctx.rounding = ROUND_FLOOR
        return (b*b*square[0]-cost)/(b-a)**2


if __name__ == "__main__":
    for num, den in [(5,4),(3,2),(2,1)]:
        intervals = {shape: strip_interval(*shape,num,den) for shape in
                     [(2,2),(2,4),(3,3),(3,4),(3,5),(4,4)]}
        square = intervals[4,4]
        for a,c in [(2,4),(3,4),(3,5)]:
            lower = mixed_lower(square,intervals[a,4],intervals[a,c],a,4)
            print(f"exp(2K)={num}/{den}, (a,b,c)=({a},4,{c}):", lower, square[1])
