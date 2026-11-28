"""Emit coefficient data only; the Lean module recomputes the grid moments and Frobenius tests."""
from pathlib import Path

from flint import nmod_poly
from sympy import factorint
from Principal77 import berlekamp_massey,free_sequence


def lit(a):
    return "#["+",".join(map(str,a))+"]"


def generate():
    out=["import Memory76","namespace Certificate77","abbrev V := Array Nat",
         "structure Factor where","  f : V","  reciprocal : V","  checks : Array (Nat × V)",
         "deriving Inhabited"]
    for p in (1013,1021):
        seq=free_sequence(3,4,p)
        f=nmod_poly(berlekamp_massey(seq,p),p)
        factors=sorted(f.factor()[1],key=lambda x:x[0].degree())
        names=[]
        for i,(h,e) in enumerate(factors):
            assert e==1
            n=h.degree()
            rev=nmod_poly(h.coeffs()[::-1],p)
            z=nmod_poly([0,1],p)
            reciprocal=rev.inverse_series_trunc(n)
            checks=[]
            for q in factorint(n):
                step=n//q
                g=pow(z,p**step,h)-z
                d,inv,_=g.xgcd(h)
                assert d==1
                checks.append(f"({step},{lit(inv.coeffs())})")
            name=f"f{p}_{i}"
            out.append(f"def {name} : Factor := ⟨{lit(h.coeffs())},{lit(reciprocal.coeffs())},{lit(checks)}⟩")
            names.append(name)
        out.append(f"def fs{p} : Array Factor := {lit(names)}")
        # Reversed product in variable z gives the recurrence denominator, Q(0)=1.
        den=nmod_poly(f.coeffs()[::-1],p)
        num=(nmod_poly(seq[:576],p)*den).truncate(576)
        d,a,b=num.xgcd(den)
        assert d==1
        out.append(f"def bez{p} : V × V := ({lit(a.coeffs())},{lit(b.coeffs())})")
    out.append("end Certificate77")
    Path(__file__).with_name("Certificate77.lean").write_text("\n".join(out)+"\n",encoding="utf8")


if __name__=="__main__":
    generate()
