"""Leading cyclotomic poles of two-plane susceptibility rows from 2D form factors."""
from functools import cache
from math import comb
from pathlib import Path
import json
import sympy as sp

from Reciprocal135 import common_denominator,mod_value,polynomial,q
from PortMod135Recover import lift_mod_p

root=Path(__file__).resolve().parent


def egf_product(a,b):
    return [sum(comb(d,j)*a[j]*b[d-j] for j in range(d+1)) for d in range(len(a))]


@cache
def unitary_minor(n,shift,order):
    """Exponential-series coefficients of det[I_(shift+i-j)(2u)]."""
    ident=[1]+[0]*order
    rows={0:ident}
    for i in range(n):
        nxt={}
        for mask,old in rows.items():
            for j in range(n):
                if mask & (1<<j):
                    continue
                a=shift+i-j
                moment=[comb(d,(d-a)//2) if d>=abs(a) and (d-a)%2==0 else 0
                        for d in range(order+1)]
                term=egf_product(old,moment)
                sign=(-1)**((mask>>(j+1)).bit_count())
                dest=nxt.setdefault(mask | (1<<j),[0]*(order+1))
                for d,x in enumerate(term):
                    dest[d]+=sign*x
        rows=nxt
    return rows[(1<<n)-1]


def trace_moment(n,m,h):
    """Constraint det(U)det(V)=1, U in U(n), V in U(m)."""
    return sum(egf_product(unitary_minor(n,l,h),unitary_minor(m,l,h))[h]
               for l in range(-(h//(n+m)),h//(n+m)+1))


def prediction(k,r):
    l,b=(r-1)//2,r//2
    k0=r*r//2
    if k<k0:
        return 0,sp.Integer(0)
    h=2*(k-k0)
    value=(1 if l==b else 2)*4**(r-1)*(q/(1-q)**2)**k0*trace_moment(2*l+1,2*b+1,h)
    return h+1,mod_value(value,sp.cyclotomic_poly(r,q))


def check_rational_rows():
    rows=[r for r in json.loads((root/"CyclotomicJet134-order6.json").read_text())["rows"] if r["j"]==1]
    rows.extend(json.loads((root/f"Reciprocal135_R1{k}.json").read_text()) for k in (6,7))
    for row in rows:
        k=row["k"]
        N,D=map(lambda key:sp.Poly(polynomial(row[key]),q),["numerator","denominator"])
        for r in range(2,k+2):
            phi=sp.Poly(sp.cyclotomic_poly(r,q),q)
            d=D
            mult=0
            while d.rem(phi).is_zero:
                mult+=1
                d=d.exquo(phi)
            degree,expected=prediction(k,r)
            assert mult==degree,(k,r,mult,degree)
            if degree:
                actual=mod_value(sp.cancel((1-q**r)**degree*N.as_expr()/D.as_expr()),phi.as_expr())
                assert actual==expected,(k,r,actual,expected)
        print("exact prior row",k,flush=True)


def check_modular(k,replay=False):
    source=json.loads((root/f"PairPlane136-mod1{k}.json").read_text())
    assert (source["j"],source["k"])==(1,k)
    if replay:
        from PortMod135 import run
        assert run(1,k,source["points"])==source
    p=source["points"][0][0]
    assert all(prime==p for prime,_ in source["points"]) and sp.isprime(p)
    assert all(sum(b["sign"]*b["values"][i] for b in source["boxes"])%p==v
               for i,v in enumerate(source["values"]))
    data=[(x,v) for (_,x),v in zip(source["points"],source["values"])]
    m=k+1
    D=common_denominator(m)
    half=lift_mod_p(data,D,p)  # generic helper normalizes candidate numerator by 14
    N=sp.Poly.from_list([half[min(i,D.degree()-i)] for i in range(D.degree()+1)],q,modulus=p)
    D=sp.Poly(14*D.as_expr(),q,modulus=p)
    for x,v in data:
        assert int(N.eval(x)-v*D.eval(x))%p==0 and D.eval(x)!=0
    # Reciprocal samples prove this rational row modulo p using the elementary
    # upper denominator and degree, regardless of how the interpolant was chosen.
    bound=(2*m-1)*sum(int(sp.totient(r)) for r in range(1,m+1))
    nodes={v for x,_ in data for v in (x,pow(x,-1,p))}
    assert len(nodes)>bound
    assert all(all(pow(x,i,p)!=1 for i in range(1,m+1)) for x,_ in data)
    simple=sp.Poly(sp.prod(sp.cyclotomic_poly(i,q) for i in range(1,m+1)),q,modulus=p)
    assert (simple**(2*m-1)).rem(D).is_zero
    common=N.gcd(D)
    N,D=N.exquo(common),D.exquo(common)
    for r in range(2,m+1):
        phi=sp.Poly(sp.cyclotomic_poly(r,q),q,modulus=p)
        d=D
        degree=0
        while d.rem(phi).is_zero:
            d=d.exquo(phi)
            degree+=1
        expected,pred=prediction(k,r)
        assert degree==expected,(k,r,degree,expected)
        if degree:
            unit=sp.Poly(1-q**r,q,modulus=p).exquo(phi)
            actual=(N*unit**degree*d.invert(phi)).rem(phi)
            num,den=sp.fraction(sp.together(pred))
            want=sp.Poly(num,q,modulus=p)*sp.Poly(den,q,modulus=p).invert(phi)
            assert actual==want.rem(phi),(k,r,actual,want)
    print("complete mod",p,"row",k,"roots",len(nodes),"fourth normalized",prediction(k,4),flush=True)


if __name__=="__main__":
    import argparse
    cmd=argparse.ArgumentParser()
    cmd.add_argument("--mod",type=int,nargs="*",default=[])
    cmd.add_argument("--replay",action="store_true",help="recompute all finite rectangle evaluations")
    opts=cmd.parse_args()
    check_rational_rows()
    for k in opts.mod:
        check_modular(k,opts.replay)
    for r in (2,3,4,5,6):
        k0=r*r//2
        print("r",r,"k0",k0,"first three",[(k,prediction(k,r)) for k in range(k0,k0+3)])
