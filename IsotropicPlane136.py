"""Inclusion-exclusion of the exact planar and one-interface families at equal K."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import json

from AxisRational134 import taylor
from PlaneShell135 import planar_row


root = Path(__file__).resolve().parent


def read(name):
    return json.loads((root / name).read_text(encoding="utf-8"))


def row_value(b, a, c):
    if a == 0:
        num, den = planar_row(b)
        nums = [Fraction(num.nth(i)) for i in range(num.degree() + 1)]
        dens = [Fraction(den.nth(i)) for i in range(den.degree() + 1)]
    else:
        filename = {7: "Reciprocal135_R17.json", 8: "Fiber136-R18.json",
                    9: "Fiber136-R19.json"}[b]
        r = read(filename)
        nums, dens = r["numerator"], r["denominator"]
    return taylor(nums, dens, c)[c]


def newly_captured(n):
    terms = []
    for a in (0, 1):
        for b in range(8-a, (n-a)//2 + 1):
            c = n-a-b
            multiplicity = len(set(permutations((a,b,c))))
            value = row_value(b,a,c)
            terms.append({"index": [a,b,c], "multiplicity": multiplicity,
                          "coefficient": str(value)})
    return terms


def main():
    p7 = read("AxisFold135.json")
    coeff = taylor(p7["numerator"],p7["denominator"],18)
    c444,c355,c445 = 55356742007,323094869536,681559271592
    df = {n: newly_captured(n) for n in range(14,19)}
    correction = {n: sum(t["multiplicity"]*Fraction(t["coefficient"])
                         for t in terms) for n,terms in df.items()}
    assert correction[14] == 0 and correction[15] > 0
    coeff[12] += c444
    coeff[13] += 3*(c355+c445)
    at14 = {(2,6,6):269149160618, (3,5,6):2809004178282,
            (4,4,6):5935489345114,(4,5,5):10778289759242}
    new14 = sum(len(set(permutations(p)))*v for p,v in at14.items())
    coeff[14] += new14
    for n,val in correction.items():
        coeff[n] += val
    true = list(map(Fraction, ["0","0","3","22","375/2","1980","24044",
        "319170","18059031/4","201010408/3","5162283633/5","16397040750",
        "266958797382","4437596650548","525549581866326/7","6448284363491202/5"]))
    assert coeff[:15] == true[:15]
    assert new14 == 67802809864614
    missing = [(a,b,15-a-b) for a in range(2,6) for b in range(a,(15-a)//2+1)
               if a+b>7]
    t = Fraction(218,1000)
    row = {}
    for r in (10,20):
        basic = Fraction(8,9)*(3*t)**(2*(r+1))/(1-3*t)**2
        row[r] = {"S_tail":float(basic), "S_tail_with_rotation":float(basic/4),
                  "whole_projector_tail_with_rotation":float(3*t*t*basic/4)}
    out = {"variable":"x=tanh(K)^2", "additional_families_above_P7":df,
           "additional_coefficients_above_P7":{n:str(v) for n,v in correction.items()},
           "corrected_diagonal_through_18":[str(i) for i in coeff],
           "P7_residual_at_14_filled_from_directional_boxes":str(new14),
           "first_residual_degree":15,"residual_at_15":str(true[15]-coeff[15]),
           "unknown_orbits_at_15":missing,
           "rigorous_bounds_at_t=109/500_displayed_as_floats":row}
    (root/"IsotropicPlane136.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print([(n, str(v)) for n,v in correction.items()], row)


if __name__ == "__main__":
    main()
