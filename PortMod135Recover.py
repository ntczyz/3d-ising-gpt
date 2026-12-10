"""Reconstruct R34 and certify it over Q from modular transfer outputs."""
from collections import defaultdict
from fractions import Fraction
from math import prod
from pathlib import Path
import argparse
import json
import sympy as sp
from Reciprocal135 import common_denominator,first_terms,q
from PlaneShell135 import highest_three

root=Path(__file__).resolve().parent


def lift_mod_p(samples,den,p):
    degree=den.degree()
    half=degree//2
    rows=[]
    for x,v in samples[:half+1]:
        base=[(pow(x,j,p)+pow(x,degree-j,p))%p for j in range(half)]
        rows.append(base+[pow(x,half,p),int(14*den.eval(x)*v%p)])
    for col in range(half+1):
        pivot=next(i for i in range(col,half+1) if rows[i][col])
        rows[pivot],rows[col]=rows[col],rows[pivot]
        a=pow(rows[col][col],-1,p)
        rows[col]=[v*a%p for v in rows[col]]
        for i,row in enumerate(rows):
            if i!=col and row[col]:
                c=row[col]
                rows[i]=[(v-c*t)%p for v,t in zip(row,rows[col])]
    return [row[-1] for row in rows]


def coeffs(poly):
    return [int(c) for c in reversed(poly.all_coeffs())]


def reconstruct():
    sampled=json.loads((root/"PortMod135-interpolate.json").read_text())
    by_prime=defaultdict(list)
    for (p,x),v in zip(sampled["points"],sampled["values"]):
        by_prime[p].append((x,v))
    d=common_denominator(7)
    half=[0]*(d.degree()//2+1)
    mod=1
    for p,samples in by_prime.items():
        cur=lift_mod_p(samples,d,p)
        half=[v+mod*(((c-v)*pow(mod,-1,p))%p) for v,c in zip(half,cur)]
        mod*=p
    half=[v if 2*v<=mod else v-mod for v in half]
    N=sum(half[min(i,d.degree()-i)]*q**i for i in range(d.degree()+1))
    n0,d0=sp.fraction(sp.cancel(N/(14*d.as_expr())))
    num,den=sp.Poly(n0,q),sp.Poly(d0,q)
    if den.eval(0)<0:
        num,den=-num,-den
    row=dict(j=3,k=4,numerator=coeffs(num),denominator=coeffs(den))
    for p,samples in by_prime.items():
        assert all((num.eval(x)-v*den.eval(x))%p==0 for x,v in samples)
    prior=json.loads((root/"CyclotomicJet134-order6.json").read_text())["rows"]
    prefix=first_terms(row["numerator"],row["denominator"],20)
    for i in range(4):
        other=next(irow for irow in prior if (irow["j"],irow["k"])==(i,3))
        assert prefix[i]==first_terms(other["numerator"],other["denominator"],4)[4]
    assert prefix[4]==2807361792  # one third of P6's first true diagonal gap at x^11
    qone=next(r for r in json.loads((root/"PlaneShell135.json").read_text()) if (r["j"],r["k"])==(3,4))
    assert highest_three(row,13)==[Fraction(qone[key]) for key in ["leading","second","third"]]
    row["first_coefficients"]=[str(x) for x in prefix]
    print("R34 coefficient at q^4",prefix[4],"at q^5",prefix[5],flush=True)
    print("reduced denominator",sp.factor(den.as_expr()),flush=True)
    return row,num,den


def certify(row,num,den,samples_dir=None,replay=False):
    primes=list(sp.primerange(50000000,50000500))[:9]
    L=sp.Poly(sp.prod(sp.cyclotomic_poly(i,q) for i in range(1,8))**13,q)
    assert L.degree()==234
    N,rest=sp.div(14*L*num,den,domain=sp.QQ)
    assert rest.is_zero and all(c.q==1 for c in N.all_coeffs())
    N=N.set_domain(sp.ZZ)
    assert all(N.nth(i)==N.nth(234-i) for i in range(235))
    r=Fraction(4,5)
    bound=56*620**14*sum(abs(int(c))*r**i for i,c in enumerate(reversed(L.all_coeffs())))/r**117
    magnitude=max(abs(int(c)) for c in N.all_coeffs())
    assert bound+magnitude<prod(primes)
    result=[]
    numlist,denlist=coeffs(num),coeffs(den)
    bundled=root/"PortMod135-certificate.json"
    stored=None if samples_dir else json.loads(bundled.read_text())
    for pi,prime in enumerate(primes):
        record=(json.loads((samples_dir/f"port34-{prime}.json").read_text(encoding="utf8"))
                if samples_dir else stored[pi])
        assert (record["j"],record["k"])==(3,4)
        pts=record["points"]
        assert len(pts)==len(record["values"])==118
        nodes=set()
        for i,((p,x),v) in enumerate(zip(pts,record["values"])):
            assert p==prime and sp.isprime(p)
            nodes.update((x,pow(x,-1,p)))
            assert all(pow(x,t,p)!=1 for t in range(1,8))
            assert sum(b["sign"]*b["values"][i] for b in record["boxes"])%p==v
            nf=sum(c*pow(x,j,p) for j,c in enumerate(numlist))%p
            df=sum(c*pow(x,j,p) for j,c in enumerate(denlist))%p
            assert df and nf==df*v%p
        assert len(nodes)==236
        if replay:
            from PortMod135 import run
            recomputed=run(3,4,pts)
            assert recomputed==record
        result.append(record)
    if samples_dir:
        bundled.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf8")
    row["certificate"]=dict(degree=L.degree(),cauchy_radius="4/5",transverse_radius="1/620",
        true_coefficient_abs_upper_bound=(bound.numerator+bound.denominator-1)//bound.denominator,
        candidate_coefficient_max_abs=magnitude,modulus_product=int(prod(primes)),
        primes=list(map(int,primes)),distinct_roots_mod_each_prime=236,
        evaluation_file="PortMod135-certificate.json")
    print("height certificate",row["certificate"],flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--certify-dir",type=Path)
    ap.add_argument("--verify",action="store_true",help="check the bundled transfer data and integer height bound")
    ap.add_argument("--replay",action="store_true",help="recompute all modular finite boxes for the certificate")
    args=ap.parse_args()
    row,num,den=reconstruct()
    destination=root/"PortMod135-R34.json"
    if args.certify_dir or args.verify or args.replay:
        certify(row,num,den,args.certify_dir,args.replay)
    if row.get("certificate") or not destination.exists():
        destination.write_text(json.dumps(row,indent=2)+"\n",encoding="utf8")
