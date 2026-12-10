"""Resolve the complete degree-eight negative-root principal part by its smallest transverse rectangle."""
from functools import cache
from pathlib import Path
import json
import sympy as sy
from EighthBulk140 import longitudinal_box


u = sy.Symbol("u")
common = sy.Poly(sy.prod(sy.cyclotomic_poly(d,u)**(9-2*d) for d in range(1,5)),u)
order = common.degree()+2


@cache
def open_jets(a,b,i,j):
    if a<1 or b<1:
        return (0,0,0)
    if i>j:
        return open_jets(b,a,j,i)
    table = longitudinal_box(a,b,2*i,2*j,order)
    raw = [table[n+1][n]-table[n][n] for n in range(order+1)]
    num = [sum(raw[k-l]*common.nth(l) for l in range(min(k,common.degree())+1))
           for k in range(order+1)]
    assert num[-2:] == [0,0]
    reduced = sy.cancel(sum(v*u**k for k,v in enumerate(num))/common.as_expr())
    n,d = map(lambda x:sy.Poly(x.subs(u,u-1),u),sy.fraction(reduced))
    p = min(exps[0] for exps,coeff in d.terms())
    assert p<=3
    terms=[]
    for k in range(p):
        terms.append((n.nth(k)-sum(terms[k-l]*d.nth(l+p) for l in range(1,k+1)))/d.nth(p))
    return tuple([0]*(3-p)+terms)


def tight(a,b,i,j):
    weights=(1,-2,1)
    return tuple(sum(da*db*open_jets(a-e,b-f,i,j)[k]
                     for e,da in enumerate(weights) for f,db in enumerate(weights))
                 for k in range(3))


def main():
    rows={}
    for i in range(5):
        j=4-i
        for a in range(1,i+2):
            for b in range(1,j+2):
                cubic,quad,simple=tight(a,b,i,j)
                if cubic or quad or simple:
                    assert 2*quad+3*cubic==0
                    rows[f"{a}x{b}:{2*i},{2*j}"]=[str(sy.Rational(cubic,2)),str(cubic+quad+simple)]
    for shape in sorted({s.split(":")[0] for s in rows}):
        values={s.split(":")[1]:v for s,v in rows.items() if s.startswith(shape+":")}
        print(shape,values,"isotropic constant",sum(sy.Rational(v[1]) for v in values.values()))
    assert sum(sy.Rational(t[0]) for t in rows.values())==sy.Rational(17,16)
    assert sum(sy.Rational(t[1]) for t in rows.values())==0
    for a,b in ((2,3),(3,3),(3,4)):
        physical=sum(sum(open_jets(a,b,i,4-i)) for i in range(5))
        assert physical == sy.Rational(3,8)*(a+b-4)
    Path(__file__).with_suffix(".json").write_text(json.dumps(rows,indent=2)+"\n")


if __name__=="__main__":
    main()
