"""Full transverse degree six of the simple cubic graph, resumming longitudinal bonds."""
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import sympy as sy


def tables(a, b, height, order):
    hmax = 6
    edges = [(1 << i) | (1 << (i+1)) for i in range(a*b) if (i+1) % a]
    edges += [(1 << i) | (1 << (i+a)) for i in range(a*(b-1))]
    # One choice of horizontal edges determines all vertical edges given the lower free end.
    # The bound holds even in the middle of adding one plane.
    bits = max(comb(height*len(edges), q).bit_length() for q in range(hmax+1)) + 1
    digit = (1 << bits)-1
    keep = (1 << (bits*(order+1)))-1
    grade = [{0: 1}] + [{} for _ in range(hmax)]
    rows = [[Fraction(0)]*(order+1)]
    for _ in range(height):
        for edge in edges:
            for h in range(hmax,0,-1):
                dst = grade[h]
                for mask, value in grade[h-1].items():
                    target = mask ^ edge
                    if target.bit_count() <= 2*(hmax-h):
                        dst[target] = dst.get(target,0) + value
        z = {h: [(grade[h].get(0,0) >> (bits*j)) & digit for j in range(order+1)]
             for h in (2,4,6)}
        row = []
        for j in range(order+1):
            pair = sum(z[2][i]*z[4][j-i] for i in range(j+1))
            triple = sum(z[2][i]*z[2][k]*z[2][j-i-k]
                         for i in range(j+1) for k in range(j+1-i))
            row.append(Fraction(z[6][j]-pair) + Fraction(triple,3))
        rows.append(row)
        for h in range(hmax+1):
            moved = {}
            for mask,value in grade[h].items():
                shifted = (value << (bits*(mask.bit_count()//2))) & keep
                if shifted:
                    moved[mask] = shifted
            grade[h] = moved
    return rows


def main():
    order = 12
    boxes = {k:tables(*k, order+1, order) for k in ((3,3),(3,4),(4,4))}
    raw = []
    for j in range(order+1):
        def height_difference(shape):
            box = boxes[shape]
            return box[j+1][j]-box[j][j]
        raw.append(height_difference((4,4))-2*height_difference((3,4))
                   +height_difference((3,3)))
    u = sy.Symbol('u')
    denom = sy.Poly((1-u)**5*(1+u)**3*(1+u+u**2),u)
    coeff = [sum(denom.nth(i)*raw[n-i] for i in range(min(n,denom.degree())+1))
             for n in range(len(raw))]
    assert coeff[denom.degree()+1:] == [0,0]
    answer = sy.factor(sum(c*u**i for i,c in enumerate(coeff))/denom.as_expr())
    print("bulk:", ", ".join(map(str,raw)))
    print("rational:", answer)
    print("lim (1+u)*A6 at -1:", sy.limit((1+u)*answer,u,-1))
    Path(__file__).with_suffix(".json").write_text(json.dumps(
        dict(bulk=list(map(str,raw)), numerator_before_reduction=list(map(str,coeff)),
             function=str(answer), physical_variable="u=tanh(K_perp)^2"), indent=2)+"\n")


if __name__ == "__main__":
    main()
