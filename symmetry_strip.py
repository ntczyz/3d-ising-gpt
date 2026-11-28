"""Free transverse boundary, periodic longitudinal boundary, exp(2K)=2."""
from fractions import Fraction

from decimal import Decimal, localcontext

import numpy as np
import sympy as sp


def transforms(side):
    maps = []
    for flip in range(2):
        for rotations in range(4):
            image = []
            for i in range(side*side):
                x, y = divmod(i, side)
                if flip:
                    x = side - 1 - x
                for _ in range(rotations):
                    x, y = y, side - 1 - x
                image.append(side*x+y)
            if image not in maps:
                maps.append(image)
    return maps


def orbits(side):
    maps = transforms(side)
    n = side**2
    todo = set(range(1 << n))
    groups = []
    for s in range(1 << n):
        if s not in todo:
            continue
        orbit = set()
        for perm in maps:
            t = sum(((s >> i) & 1) << j for i, j in enumerate(perm))
            orbit.update((t, ((1 << n)-1)^t))
        todo.difference_update(orbit)
        groups.append(sorted(orbit))
    return groups


def aligned(s, side):
    return sum(((s >> i) ^ (s >> j)) & 1 == 0
               for i in range(side**2) for j in
               ([i+1] if i%side+1 < side else []) +
               ([i+side] if i//side+1 < side else []))


def quotient(side, groups):
    n = side**2
    return sp.Matrix([[sum(1 << (aligned(s, side) + n - (s^t).bit_count())
                            for t in orbit) for orbit in groups]
                      for s in (o[0] for o in groups)])


def multiply(vector, side, weights):
    out = vector.copy()
    for j in range(side**2):
        block = out.reshape(-1, 2, 1 << j)
        lo, hi = block[:, 0].copy(), block[:, 1].copy()
        block[:, 0], block[:, 1] = 2*lo+hi, lo+2*hi
    return out * weights


def weights_for(side, boundary):
    n = side**2
    weights = []
    for s in range(1 << n):
        power = aligned(s, side)
        for i in range(side):
            pairs = [(i*side, i*side+side-1), (i, (side-1)*side+i)]
            for a,b in pairs:
                if boundary == "periodic":
                    power += int((s>>a & 1) == (s>>b & 1))
                elif boundary == "pinned":
                    power += (s>>a & 1) + (s>>b & 1)
        weights.append(1 << power)
    return weights


def certify(side, boundary):
    n = side**2
    weights = weights_for(side, boundary)
    wf = np.array(weights, dtype=float)
    vec = np.ones_like(wf)
    for _ in range(300):
        step = multiply(vec, side, wf)
        ratios = step/vec
        vec = step / max(step)
        if max(ratios)/min(ratios)-1 < 1e-12:
            break
    # Discard the floating point eigenvalue. Recheck a positive integer vector.
    trial = [max(1, round(float(v)*2**100)) for v in vec]
    image = multiply(np.array(trial, dtype=object), side,
                     np.array(weights,dtype=object)).tolist()
    lower = upper = Fraction(image[0],trial[0])
    for x,y in zip(image,trial):
        if x*lower.denominator < y*lower.numerator:
            lower = Fraction(x,y)
        if x*upper.denominator > y*upper.numerator:
            upper = Fraction(x,y)
    return lower,upper


def pressure(side, boundary, rho):
    # Each bond weight has a common factor exp(-K), K=ln(2)/2.
    with localcontext() as ctx:
        ctx.prec = 45
        k = Decimal(2).ln()/2
        lr = Decimal(rho.numerator).ln()-Decimal(rho.denominator).ln()
        if boundary == "pinned":
            volume=(side+1)**2
            return (lr+(4*side+3)*2*k)/volume-3*k
        missing = 2*side if boundary == "free" else 0
        return (lr-(3*side**2-missing)*k)/side**2


def exact_comparison(side, groups):
    q = quotient(side, groups)
    x = sp.Symbol("x")
    factors = q.charpoly(x).as_poly().factor_list()[1]
    print(" axial factors:", [(f.degree(),m) for f,m in factors])
    if side == 3:
        g = max((f for f,m in factors),key=lambda f:f.degree())
        assert g.degree()==48 and g.nth(47)==-7478541
        assert g.set_modulus(41).is_irreducible
        assert sorted((int(-f.nth(0)),m) for f,m in factors if f.degree()==1)==[(1728,1),(15552,2)]
        print(" degree-48 factor irreducible modulo 41; trace coefficient",g.nth(47))
    else:
        print(" two-plane polynomial:",(q*q).charpoly(x).as_expr())


if __name__ == "__main__":
    for side in range(1,5):
        groups=orbits(side)
        rho=certify(side,"free")
        print(side,len(groups),"free pressure range",*[pressure(side,"free",r) for r in rho], flush=True)
        if side<=3:
            exact_comparison(side,groups)
        if side>=2:
            low=certify(side,"pinned")[0]
            high=certify(side,"periodic")[1]
            print(" bulk bracket",pressure(side,"pinned",low),pressure(side,"periodic",high))
            print(" exact spectral witnesses",low,high,flush=True)

