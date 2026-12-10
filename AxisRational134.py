"""Isotropic chamber sums built from exact longitudinal vacuum-eigenvalue jets."""
from fractions import Fraction
from pathlib import Path
import json
import sympy as sp


here = Path(__file__).resolve().parent
x = sp.symbols("x")


def polynomial(coeffs):
    return sp.Poly.from_list(list(reversed(coeffs)), x).as_expr()


def taylor(num, den, n):
    a = []
    for i in range(n + 1):
        value = num[i] if i < len(num) else 0
        value -= sum(den[j]*a[i-j] for j in range(1, min(len(den), i+1)))
        a.append(Fraction(value, den[0]))
    return a


def folded(jets, cutoff, degree):
    result = [Fraction(0)]*(degree+1)
    rational = 0
    for (j, k), (num, den) in jets.items():
        if j+k > cutoff:
            continue
        a = taylor(num, den, degree)
        weight = 3 if j == k else 6
        tie = 1 if j == k else 3
        prefix = sum(v*x**i for i,v in enumerate(a[:k+1]))
        rational += x**(j+k)*(weight*(polynomial(num)/polynomial(den)-prefix)
                               + tie*a[k]*x**k)
        for i in range(k,degree-j-k+1):
            result[i+j+k] += (tie if i == k else weight)*a[i]
    return sp.cancel(rational), result


def main():
    items = json.loads((here/"CyclotomicJet134-order6.json").read_text())["rows"]
    jets = {(r["j"], r["k"]): (r["numerator"], r["denominator"]) for r in items}
    for (j,k),(num,den) in jets.items():
        r = polynomial(num)/polynomial(den)
        target = 0 if j else -sp.Rational(1,k)
        assert sp.cancel(r + r.subs(x,1/x) - target) == 0
    from IsotropicLiterature133 import transfer_series
    direct = transfer_series(20)[::2]
    direct.append(Fraction(16397040750))  # Arisue & Fujiwara, Table I
    report = []
    for m in range(1,7):
        fun, coeffs = folded(jets, m, 11)
        first = (3*(m+1)+1)//2
        assert coeffs[:first] == direct[:first]
        num, den = sp.fraction(fun)
        report.append(dict(cutoff=m, first_uncovered_power_x=first,
                           gap_at_first=str(direct[first]-coeffs[first]),
                           numerator_ascending=[int(v) for v in reversed(sp.Poly(num,x).all_coeffs())],
                           denominator_ascending=[int(v) for v in reversed(sp.Poly(den,x).all_coeffs())]))
        print(m, first, direct[first]-coeffs[first], sp.factor(den))
    assert Fraction(report[4]["gap_at_first"]) == Fraction(55027936,3)
    (here/"AxisRational134.json").write_text(json.dumps(report,indent=2)+"\n")


if __name__ == "__main__":
    main()
