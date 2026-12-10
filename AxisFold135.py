"""Fold all seven transverse grades onto the physical isotropic variable."""
import json
from fractions import Fraction
from pathlib import Path
import sympy as sp
from AxisRational134 import folded, polynomial, x

root = Path(__file__).resolve().parent


def load(name):
    return json.loads((root/name).read_text(encoding="utf-8"))


def normalized_residue(fun, r, order):
    phi = sp.Poly(sp.cyclotomic_poly(r,x),x,domain=sp.QQ)
    num, den = (sp.Poly(t,x,domain=sp.QQ) for t in sp.fraction(sp.cancel(fun*(1-x**r)**order)))
    return ((num % phi)*den.invert(phi) % phi).as_expr()


def coefficients(poly):
    return [int(v) for v in reversed(sp.Poly(poly,x).all_coeffs())]


def main():
    rows = load("CyclotomicJet134-order6.json")["rows"] + [
        load(f"Reciprocal135_R{j}{7-j}.json") for j in range(3)]
    r34 = load("PortMod135-R34.json")
    if (root/"Reciprocal135_R34.json").exists():
        other = load("Reciprocal135_R34.json")
        assert all(r34[k]==other[k] for k in ("numerator", "denominator"))
    rows.append(r34)
    jets = {(r["j"],r["k"]):(r["numerator"],r["denominator"]) for r in rows}
    p7, a = folded(jets, 7, 14)
    p6 = folded(jets, 6, 14)[0]
    # Arisue & Fujiwara, Table I, high-temperature pressure, indices in x=z².
    true = list(map(Fraction, ["0","0","3","22","375/2","1980","24044","319170",
        "18059031/4","201010408/3","5162283633/5","16397040750","266958797382",
        "4437596650548","525549581866326/7"]))
    assert a[:12] == true[:12]
    omitted = [true[i]-a[i] for i in (12,13,14)]
    assert omitted[0] == 55356742007
    t7 = sp.cancel(sum(2*polynomial(n)/polynomial(d) for (j,k),(n,d) in jets.items() if j+k==7))
    correction = sp.cancel(p7-p6-3*x**7*t7)
    assert sp.denom(correction).is_Integer
    residues = [normalized_residue(t7,r,d) for r,d in ((2,9),(3,5),(4,1))]
    assert residues[0] == 5680288 and residues[2] == 19
    assert normalized_residue(p7,4,1) == -57*x
    scaled = sp.cancel(t7*(1-x)**13)
    laurent = [sp.factor((-1)**i*sp.diff(scaled,x,i).subs(x,1)/sp.factorial(i)) for i in range(3)]
    assert laurent == [sp.Rational(86903888779,2), -sp.Rational(1129750554127,4),
                        sp.Rational(262697819776319,324)]
    num,den = sp.fraction(p7)
    out = {"variable":"x=tanh(K)^2","observable":"reduced log partition function per site",
           "numerator":coefficients(num),"denominator":coefficients(den),
           "first_omissions_x12_x13_x14":list(map(str,omitted)),
           "c355_plus_c445":str(omitted[1]/3),"T7_normalized_top_poles_at_2_3_4":list(map(str,residues)),
           "T7_leading_three_at_one":list(map(str,laurent))}
    assert polynomial(out["numerator"])/polynomial(out["denominator"]) == p7
    (root/"AxisFold135.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("first omissions",omitted,"c355+c445",omitted[1]/3)
    print("normalized poles",residues,"diagonal approximant at i",normalized_residue(p7,4,1))


if __name__ == "__main__":
    main()
