"""Build a reproducible, division-free Lean certificate for the seventh transverse grade."""
from pathlib import Path
import json
import sympy as sp
from Reciprocal135 import polynomial,mod_value,q

root=Path(__file__).resolve().parent


def horner(poly):
    coeff=sp.Poly(poly,q).all_coeffs()
    result=str(coeff[0])
    for c in coeff[1:]:
        result=f"({result}*q + ({c}))"
    return result


def main():
    total=0
    reports=[]
    for j in range(4):
        k=7-j
        row=json.loads((root/f"Reciprocal135_R{j}{k}.json").read_text())
        R=polynomial(row["numerator"])/polynomial(row["denominator"])
        total+=2*R
        targets=[mod_value((1-q**r)**(17-4*r)*R,sp.cyclotomic_poly(r,q)) for r in (2,3,4)]
        reports.append([str(x) for x in targets])
    total=sp.cancel(total)
    num,den=sp.fraction(total)
    if den.subs(q,0)<0:
        num,den=-num,-den
    output=["import Mathlib.Tactic.Ring","import Mathlib.Tactic.NormNum",
            "namespace Reciprocal135Residues",
            "def numerator {A : Type*} [CommRing A] (q : A) : A :=\n  "+horner(num)]
    for r,val in [(2,sp.Integer(5680288)),(3,sp.Rational(40832,9)),(4,sp.Integer(19))]:
        e=17-4*r
        normalized=sp.cancel((1-q**r)**e*num/den)
        assert mod_value(normalized,sp.cyclotomic_poly(r,q))==val
        # (1-q^r)^e divides denominator only up to regular factors. For the chosen
        # D7, every divisor of q^r-1 occurs to at least e, so actually divides it.
        clean=sp.cancel(den/(1-q**r)**e)
        assert sp.denom(clean)==1
        N,D=val.as_numer_denom()
        phi=sp.cyclotomic_poly(r,q)
        test=sp.Poly(D*num-N*clean,q)
        quot=test.exquo(sp.Poly(phi,q))
        expr={2:"1+q",3:"1+q+q^2",4:"1+q^2"}[r]
        output.extend([
            f"def regular{r} {{A : Type*}} [CommRing A] (q : A) : A :=\n  {horner(clean)}",
            f"theorem leading{r} {{A : Type*}} [CommRing A] (q : A) (h : {expr}=0) :",
            f"    {D}*numerator q = {N}*regular{r} q := by",
            f"  have hp : {D}*numerator q - {N}*regular{r} q = ({horner(quot.as_expr())})*({expr}) := by",
            f"    unfold numerator regular{r}", "    ring",
            "  rw [h,mul_zero] at hp","  exact sub_eq_zero.mp hp",f"#print axioms leading{r}"])
    output.append("end Reciprocal135Residues")
    (root/"Reciprocal135Residues.lean").write_text("\n".join(output)+"\n",encoding="utf8")
    print("directional normalized residues by row (0,7), (1,6), (2,5), (3,4)",reports)


if __name__=="__main__":
    main()
