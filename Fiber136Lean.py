"""Emit small ring certificates for normalized fourth-root coefficients from the recovered rows."""
from pathlib import Path
import json
from math import lcm
import sympy as sp
from Reciprocal135 import polynomial,q
from Fiber136modes import mode

root=Path(__file__).resolve().parent


def lean_list(values):
    return "[\n  "+",\n  ".join(",".join(map(str,values[i:i+6])) for i in range(0,len(values),6))+"]"


def main():
    out=["import PortMod135","namespace Fiber136","open PortMod135","open scoped BigOperators",
        "/-- Two independent copies of one finite Ising plane with the same marked spin pair. -/",
        "theorem two_planes {S A : Type*} [Fintype S] [CommRing A] (w f : S → A) :",
        "    (∑ s, ∑ t, (w s*f s)*(w t*f t)) = (∑ s, w s*f s)^2 := by",
        "  rw [pow_two,Finset.sum_mul]","  apply Finset.sum_congr rfl",
        "  intro s _","  rw [Finset.mul_sum]","#print axioms two_planes",
        "theorem stride_six {A : Type*} [CommRing A] (z : A) (h : z^2 = -1) :",
        "    z^6 = -1 := by","  rw [show z^6=(z^2)^3 by ring,h]","  ring",
        "theorem stride_seventeen {A : Type*} [CommRing A] (z : A) (h : z^2 = -1) :",
        "    (1-z^6)^17=131072 := by","  rw [stride_six z h]","  ring","#print axioms stride_seventeen",
        "/-- Even and odd subsequences of a cubic fourth-root pole alternate a quadratic polynomial. -/",
        "def alt (a b c : ℤ) (m : ℕ) : ℤ := (-1:ℤ)^m*(a+b*(m:ℤ)+c*(m:ℤ)^2)",
        "theorem alt_cubic (a b c : ℤ) (m : ℕ) :",
        "    alt a b c (m+3)+3*alt a b c (m+2)+3*alt a b c (m+1)+alt a b c m = 0 := by",
        "  simp only [alt,pow_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]","  ring","#print axioms alt_cubic"]
    for k in (8,9):
        file=root/f"Fiber136-R1{k}.json"
        if not file.exists(): continue
        row=json.loads(file.read_text())
        n=row["numerator"]
        order=row["phi4_order"]
        dd=sp.Poly(sp.cancel(polynomial(row["denominator"])/(1-q**4)**order),q,domain=sp.ZZ)
        d=[int(c) for c in reversed(dd.all_coeffs())]
        numerator,divisor=sp.Rational(row["normalized"]).as_numer_denom()
        out.extend([f"def num{k} : List ℤ := {lean_list(n)}",f"def den{k} : List ℤ := {lean_list(d)}"])
        for key,cs in [("num",n),("den",d)]:
            rem=sp.Poly(sp.rem(polynomial(cs),q*q+1,q),q)
            out.append(f"theorem {key}{k}_i : gaussian {key}{k} = ({rem.nth(0)}, {rem.nth(1)}) := by decide")
        out.extend([f"theorem normalized{k} {{A : Type*}} [CommRing A] (z : A) (h : z^2 = -1) :",
            f"    {divisor}*horner z num{k} = {numerator}*horner z den{k} := by",
            f"  rw [horner_i z h,horner_i z h,num{k}_i,den{k}_i]",
            "  norm_num","  all_goals ring",f"#print axioms normalized{k}"])
        vals=mode(row)
        scale=lcm(*(int(sp.denom(x)) for x in vals))
        modulus=sp.Poly((1+q*q)**order,q)
        regular=sp.Poly(polynomial(row["denominator"]),q).exquo(modulus)
        kernel=sp.Poly((1-q*q)*sum(int(scale*v)*q**j*(1+q*q)**(order-1-j) for j,v in enumerate(vals)),q)
        quotient=(scale*sp.Poly(polynomial(n),q)-regular*kernel).exquo(modulus)
        labels=[(f"regular{k}",regular),(f"mode{k}",kernel),(f"quotient{k}",quotient)]
        for label,v in labels:
            out.append(f"def {label} : List ℤ := "+lean_list([int(c) for c in reversed(v.all_coeffs())]))
        out.extend([f"theorem isolate{k} {{A : Type*}} [CommRing A] (z : A) :",
            f"    {scale}*horner z num{k} = horner z regular{k} * horner z mode{k} +",
            f"      (1+z^2)^{order} * horner z quotient{k} := by",
            f"  norm_num [horner,num{k},regular{k},mode{k},quotient{k}]",
            "  ring",f"#print axioms isolate{k}"])
    out.append("end Fiber136")
    (root/"Fiber136.lean").write_text("\n".join(out)+"\n",encoding="utf-8")

if __name__=="__main__":
    main()
