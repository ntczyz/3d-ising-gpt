"""Isolate the complete fourth-period component of the longitudinal coefficient sequence."""
import json
from math import comb,lcm
from pathlib import Path
import sympy as sp
from Reciprocal135 import first_terms,polynomial,q

root=Path(__file__).resolve().parent

def mode(row):
    n,d=map(lambda key:sp.Poly(polynomial(row[key]),q,domain=sp.QQ),("numerator","denominator"))
    phi=sp.Poly(1+q*q,q,domain=sp.QQ)
    h=row["phi4_order"]
    modulus=phi**h
    regular=d.exquo(modulus)
    p=(n*regular.invert(modulus)).rem(modulus)
    basis=[sp.Poly((1-q*q)*q**j*(1+q*q)**(h-j-1),q,domain=sp.QQ).rem(modulus) for j in range(h)]
    lhs=sp.Matrix([[b.nth(i) for b in basis] for i in range(2*h)])
    rhs=sp.Matrix([p.nth(i) for i in range(2*h)])
    values=tuple(next(iter(sp.linsolve((lhs,rhs)))))
    assert len(values)==h and all(y.is_Rational for y in values)
    coord=q/(1+q*q)
    part=(1-q*q)/(1+q*q)*sum(y*coord**j for j,y in enumerate(values))
    rest=sp.cancel(n.as_expr()/d.as_expr()-part)
    assert not sp.Poly(sp.denom(rest),q).rem(phi).is_zero
    return values

if __name__=="__main__":
    report=[]
    for k in (8,9):
        path=root/f"Fiber136-R1{k}.json"
        if path.exists():
            row=json.loads(path.read_text())
            vals=mode(row)
            seq=first_terms(row["numerator"],row["denominator"],6*(2*k+1)+18)
            def periodic(n):
                a=vals[0]
                b=vals[1] if len(vals)>1 else 0
                c=vals[2] if len(vals)>2 else 0
                m=n//2
                return (-1)**m*(n*b if n%2 else 2*a-c*m*m)
            order=2*k+1
            for n in range(1,19):
                # Every period-1,2,3 component has polynomial degree <2k+1.
                assert sum((-1)**(order-j)*comb(order,j)*(seq[n+6*j]-periodic(n+6*j))
                           for j in range(order+1))==0
            report.append({"k":k,"fourth_mode_v_times_polynomial_in_x":[str(v) for v in vals],
                           "validated_stride6_order":order,"verified_n":list(range(1,19))})
            print(k,vals,flush=True)
    (root/"Fiber136-modes.json").write_text(json.dumps(report,indent=2)+"\n")
