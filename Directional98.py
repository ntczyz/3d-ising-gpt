"""Infinite-lattice axial two-point function, with independent edge variables.

Conditional spin elimination at an arbitrary source. Directional budgets and
the Walsh mask are tracked simultaneously. Integer arithmetic modulo 16 is
exact because the even conditional denominator has constant term one.
"""
from functools import cache
from itertools import product


def calculate(degree, modulus):
    base = 64
    shifts = (-1, 1, -base, base, -base**2, base**2)
    origin = 32*(1+base+base**2)
    directions = [tuple(((m >> (2*j)) & 3).bit_count() for j in range(3))
                  for m in range(64)]
    even = [m for m in range(1,64) if m.bit_count()%2==0]
    choices = [tuple(shifts[j] for j in range(6) if m >> j & 1) for m in range(64)]
    @cache
    def local(i,j,k,mask):
        v = int(directions[mask] == (i,j,k) and mask.bit_count()%2==1)
        for m in even:
            a,b,c = directions[m]
            if i>=a and j>=b and k>=c:
                v -= local(i-a,j-b,k-c,mask^m)
        return v % modulus if modulus else v
    @cache
    def rules(i,j,k):
        out = []
        for a,b,c in product(range(i+1),range(j+1),range(k+1)):
            if (a+b+c)%2==0: continue
            for m in range(1,64,1):
                if m.bit_count()%2==0: continue
                z = local(a,b,c,m)
                if z:
                    out.append((i-a,j-b,k-c,choices[m],z))
        return out
    @cache
    def bounds(points):
        # A separating plane at odd source parity requires an odd number
        # of crossings in that direction. At this order, relative
        # coordinates lie strictly between -32 and +32.
        out = []
        for div in (1,base,base**2):
            xs = sorted(((v+origin)//div)%base for v in points)
            out.append(sum(xs[k+1]-xs[k] for k in range(0,len(xs),2)))
        return out
    @cache
    def solve(points,i,j,k):
        if not points: return int(i+j+k==0)
        if len(points)>2*(i+j+k): return 0
        if any(z>h or (h-z)%2 for z,h in zip(bounds(points),(i,j,k))): return 0
        other = frozenset(points[1:])
        val = 0
        for a,b,c,m,v in rules(i,j,k):
            ss = sorted(other.symmetric_difference(m))  # first source at 0
            if len(ss)>2*(a+b+c): continue
            reduced = tuple(e-ss[0] for e in ss)
            val += v*solve(reduced,a,b,c)
        return val%modulus if modulus else val
    result = {}
    for a in range(1,degree+1,2):
        for b in range(0,degree-a+1,2):
            c = degree-a-b
            if c < b: continue
            value = solve((0,1),a,b,c)
            result[(a,b,c)] = value
    return result


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--degree",type=int,default=13)
    ap.add_argument("--modulus",type=int,default=0,help="0 computes signed integer coefficients")
    args = ap.parse_args()
    assert args.degree%2 == 1 and 0 < args.degree < 30
    assert args.modulus==0 or args.modulus>1
    results = calculate(args.degree,args.modulus)
    print("axial,transverse1,transverse2,coefficient")
    for exp, value in results.items():
        print(*exp,value,sep=",")
    total = sum((1 if b==c else 2)*v for (a,b,c),v in results.items())
    import sys
    print("total",total%args.modulus if args.modulus else total,file=sys.stderr)
