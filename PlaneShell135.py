"""Residues of the cubic-model axial jets from a square quantum plane.

q=1-delta, horizontal/vertical transverse activities are delta*h, delta*g.
Only integer additions and multiplications are used inside each box.
"""
from fractions import Fraction
from functools import cache
from math import comb, lcm
from pathlib import Path
import json


def flips(width, height):
    edges = [[], []]
    for y in range(height):
        for x in range(width):
            v = x + width*y
            if x+1 < width:
                edges[0].append((1 << v) ^ (1 << (v+1)))
            if y+1 < height:
                edges[1].append((1 << v) ^ (1 << (v+width)))
    return edges


@cache
def box(width, height, j, k):
    """Energy coefficient and its derivative marking flips that change |S|."""
    if min(width, height) <= 0 or (width == 1 and j) or (height == 1 and k):
        return Fraction(0),Fraction(0)
    A,B = 2*j,2*k
    half = j+k
    scale = lcm(*range(1, min(half,width*height//2)+1))
    edges = flips(width, height)
    reach = {(0,0): {0}}
    for d in range(1,half+1):
        for a in range(max(d-B,0),min(d,A)+1):
            b = d-a
            states = set()
            if a:
                states.update(s^e for s in reach[a-1,b] for e in edges[0])
            if b:
                states.update(s^e for s in reach[a,b-1] for e in edges[1])
            reach[a,b] = states
    vectors = {(0,0): {0:1}}
    marked_vectors = {(0,0): {}}
    energy = {}
    marked_energy = {}
    for n in range(1,A+B+1):
        for a in range(max(n-B,0),min(n,A)+1):
            b=n-a
            if n < half:
                states=reach[a,b]
            elif n > half:
                states=reach[A-a,B-b]
            else:
                states=reach[a,b] & reach[A-a,B-b]
            left = vectors.get((a-1,b), {})
            right = vectors.get((a,b-1), {})
            ml = marked_vectors.get((a-1,b), {})
            mr = marked_vectors.get((a,b-1), {})
            if a%2 == 0 and b%2 == 0:
                value=sum(left.get(e,0) for e in edges[0])+sum(right.get(e,0) for e in edges[1])
                mvalue=value+sum(ml.get(e,0) for e in edges[0])+sum(mr.get(e,0) for e in edges[1])
                if value or mvalue:
                    energy[a,b]=value
                    marked_energy[a,b]=mvalue
            # psi(0)=1 at degree zero, hence division is only for non-vacuum.
            corrections=[(v,marked_energy[i,jj],vectors[a-i,b-jj],marked_vectors[a-i,b-jj])
                         for (i,jj),v in energy.items()
                         if i<=a and jj<=b and i+jj<n]
            result,mresult={},{}
            for s in states:
                if not s:
                    continue
                rhs=sum(left.get(s^e,0) for e in edges[0]) + sum(right.get(s^e,0) for e in edges[1])
                mrhs=sum(ml.get(s^e,0) for e in edges[0])+sum(mr.get(s^e,0) for e in edges[1])
                mrhs+=sum(left.get(s^e,0) for e in edges[0] if (s&e) in (0,e))
                mrhs+=sum(right.get(s^e,0) for e in edges[1] if (s&e) in (0,e))
                rhs-=sum(v*previous.get(s,0) for v,mv,previous,mp in corrections)
                mrhs-=sum(mv*previous.get(s,0)+v*mp.get(s,0) for v,mv,previous,mp in corrections)
                if rhs:
                    result[s]=rhs*(scale//(s.bit_count()//2))
                if mrhs:
                    mresult[s]=mrhs*(scale//(s.bit_count()//2))
            vectors[a,b]=result
            marked_vectors[a,b]=mresult
    return tuple(Fraction(values.get((A,B),0), scale**(A+B-1)) for values in (energy,marked_energy))


def bulk(j,k):
    return tuple(sum((-1)**(u+v)*box(j+1-u,k+1-v,j,k)[i] for u in range(2) for v in range(2))
                 for i in range(2))


def leading_at_one(row,order):
    # coefficients in delta=1-q from the binomial theorem
    def first(poly):
        for m in range(len(poly)):
            value=(-1)**m * sum(c*comb(i,m) for i,c in enumerate(poly) if i>=m)
            if value:
                return m,value
        raise ValueError("unexpected zero polynomial")
    nd,nc=first(row["numerator"])
    dd,dc=first(row["denominator"])
    assert dd-nd <= order
    return Fraction(nc,dc) if dd-nd == order else Fraction(0)


def highest_three(row,order):
    def translate(poly):
        return [(-1)**m * sum(c*comb(i,m) for i,c in enumerate(poly) if i>=m)
                for m in range(len(poly))]
    num=translate(row["numerator"])
    den=translate(row["denominator"])
    den_order=next(i for i,v in enumerate(den) if v)
    den=den[den_order:]+[0,0,0]
    result=[]
    for n in range(3):
        index=n+den_order-order
        v=num[index] if 0<=index<len(num) else 0
        result.append((Fraction(v)-sum(den[i]*result[n-i] for i in range(1,n+1)))/den[0])
    return result


def planar_row(k):
    """Full Onsager row R_(0,k), with a common (1-q)^(2k-1) denominator."""
    import sympy as sp
    q=sp.Symbol("q")
    numerator=0
    for p in range(k+1):
        pref=Fraction((-1)**(k+p+1)*comb(k+p,2*p)*comb(2*p,p),2*(k+p))
        for r in range(k-p+1):
            d=k+p-r
            moment=(sum(comb(d-1,i)**2*q**i for i in range(d)) if d else 1)
            power=2*k-1+2*p-(2*d-1 if d else 0)
            numerator+=pref*(-1)**r*comb(k-p,r)*(2*(1+q))**(k-p-r)*moment*(1-q)**power
    return sp.Poly(numerator,q),sp.Poly((1-q)**(2*k-1),q)


if __name__ == "__main__":
    root=Path(__file__).parent
    jets=json.loads((root/"CyclotomicJet134-order6.json").read_text())["rows"]
    earlier={(r["j"],r["k"]): highest_three(r,2*(r["j"]+r["k"])-1) for r in jets}
    values={}
    rows=[]
    for m in range(1,8):
        total=Fraction(0)
        for j in range(m//2+1):
            k=m-j
            val,mark=bulk(j,k)
            values[j,k]=values[k,j]=val
            d=2*m-1
            third=mark/24 + Fraction(d*(3*d-5),24)*val
            third+=Fraction(2*j-2,3)*values.get((j-1,k),0)+Fraction(2*k-2,3)*values.get((j,k-1),0)
            second=-d*val/2-(Fraction(1,2) if m==1 else 0)
            if m<=6:
                assert [val,second,third]==earlier[j,k], (j,k,mark,[val,second,third],earlier[j,k])
            if not j:
                assert val==(comb(2*k-2,k-1)//k)**2
            rows.append(dict(j=j,k=k,leading=str(val),second=str(second),
                             third=str(third),pair_response=str(mark)))
            total+=(1 if j==k else 2)*val
            print(j,k,val,flush=True)
        print("total",m,total,flush=True)
    (root/"PlaneShell135.json").write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
    import sympy as sp
    for k in range(1,8):
        N,D=planar_row(k)
        q=N.gens[0]
        if k<=6:
            r=next(r for r in jets if (r["j"],r["k"])==(0,k))
            def poly(values):
                return sp.Poly.from_list(list(reversed(values)),q)
            assert (N*poly(r["denominator"])-D*poly(r["numerator"])).is_zero
        assert N.eval(1)==(comb(2*k-2,k-1)//k)**2
    c077=sum(N.nth(i)*comb(12+7-i,7-i) for i in range(8))
    print("R07 numerator",N.as_expr(),"over (1-q)^13")
    print("first planar supplement to P6",3*c077,"at x^14")
