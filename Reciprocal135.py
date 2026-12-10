"""Check reciprocity predictions and calibrated diagonal-null residues on stored Ising jets."""
from fractions import Fraction
from math import comb, lcm
from pathlib import Path
import json
import sympy as sp


q = sp.symbols("q")
root = Path(__file__).resolve().parent


def polynomial(values):
    return sum(c*q**i for i, c in enumerate(values))


def first_terms(numerator, denominator, n):
    terms = []
    for i in range(n + 1):
        rhs = numerator[i] if i < len(numerator) else 0
        rhs -= sum(denominator[j]*terms[i-j] for j in range(1,min(i+1,len(denominator))))
        terms.append(Fraction(rhs, denominator[0]))
    return terms


def extrapolate(values, step):
    # Newton forward formula at a possibly negative integer grid position.
    result = Fraction(0)
    order = len(values)
    while values:
        k = order - len(values)
        choose = comb(step,k) if step >= 0 else (-1)**k*comb(-step+k-1,k)
        result += choose*values[0]
        values = [b-a for a,b in zip(values,values[1:])]
    return result


def mod_value(expr, modulus):
    num, den = sp.fraction(sp.cancel(expr))
    return sp.rem(num*sp.invert(den,modulus,q),modulus,q)

def common_denominator(s):
    result = sp.Poly(1,q,domain=sp.ZZ)
    for r in range(1,(s+1)//2+1):
        result *= sp.Poly(sp.cyclotomic_poly(r,q),q)**(2*s-4*r+3)
    return -result  # constant +1, because the multiplicity of q-1 is odd


def recover_from_half(D, prefix, b):
    """N=D(R-b/2) is palindromic; use only coefficients through floor(deg D / 2)."""
    d=D.degree()
    assert len(prefix)==d//2+1
    low=[prefix[0]-b/2,*prefix[1:]]
    half=[sum(D.nth(i-j)*low[j] for j in range(i+1)) for i in range(len(low))]
    numerator=polynomial([half[min(i,d-i)] for i in range(d+1)])
    return b/2+numerator/D.as_expr()


if __name__ == "__main__":
    rows = json.loads((root/"CyclotomicJet134-order6.json").read_text())["rows"]
    for row in rows:
        j,k = row["j"],row["k"]
        n,d = row["numerator"],row["denominator"]
        denominator = sp.Poly(polynomial(d),q)
        period, order = 1,0
        for r in range(1, j+k+2):
            phi = sp.Poly(sp.cyclotomic_poly(r,q),q)
            e=0
            while denominator.rem(phi).is_zero:
                e+=1
                denominator=denominator.exquo(phi)
            if e:
                period,order=lcm(period,r),max(order,e)
        assert denominator.degree()==0
        coeff=first_terms(n,d,(order+3)*period)
        for i in range(-2*period,2*period+1):
            start=i%period or period
            sample=[coeff[start+h*period] for h in range(order)]
            pred=extrapolate(sample,(i-start)//period)
            boundary=2*coeff[0] if j else Fraction(1,k)
            assert pred==(coeff[abs(i)] if i else boundary)
        D=common_denominator(j+k)
        b=sp.S.Zero if j else -sp.Rational(1,k)
        prefix=first_terms(n,d,D.degree()//2)
        result=recover_from_half(D,prefix,b)
        assert sp.cancel(result-polynomial(n)/polynomial(d))==0
    print(f"{len(rows)} physical rows at total transverse degree at most 6: "
          "even quasi-polynomial reflection and planar boundary value verified.")
    print("All 15 full rational rows reconstructed exactly from half-numerators "
          "using the predicted common denominator. Degrees through s=10:",
          [common_denominator(s).degree() for s in range(1,11)])
    A=q/(1-q)**2
    for r,scale in [(2,32),(3,-108)]:
        modulus=sp.cyclotomic_poly(r,q)
        target=sum((1+(j!=k))*polynomial(row["numerator"])/polynomial(row["denominator"])
                   for row in rows for j,k in [(row["j"],row["k"])] if j+k==2*r-1)
        expected=mod_value((1-q**r)*target,modulus)
        got=mod_value(8*scale*A**(r+2),modulus)
        assert expected==got
        print(f"r={r}: scale {scale} gives the physical normalized residue {expected}.")
