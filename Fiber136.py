"""Recover a true one-seam row over Q from integer-valued ordinary open-box transfer."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sympy as sp
from Reciprocal135 import first_terms, mod_value, polynomial, q, recover_from_half
from Reciprocal135_packed import box_difference, extract
from Reciprocal135_row import coeffs
from Fiber136orbit import box as orbit_box

root=Path(__file__).resolve().parent

def run(k,only_width=None):
    s=k+1
    D=sp.Poly(-1,q)
    for r in range(1,(s+1)//2+1):
        e=max(0,2*s-4*r+3-2*max(0,r-3))
        D*=sp.Poly(sp.cyclotomic_poly(r,q),q)**e
    needed=D.degree()//2+1
    count=needed+2
    e=3*(k+1)-2
    maxcoef=4*(2*s)*2**(count-1)*(8*e)**(2*s)
    bits=((maxcoef.bit_length()+16)//16)*16
    total=0
    for M,sign in [(k+1,1),(k,-1)]:
        if only_width is not None and only_width!=M:
            continue
        checkpoint=root/f"Fiber136-box-{M}-{k}-{count}-{bits}.json"
        if checkpoint.exists():
            packed=int(json.loads(checkpoint.read_text())["packed"],16)
        else:
            packed=(orbit_box(M,k,count,bits) if k>=9 else box_difference(2,M,2,2*k,count,bits))
            checkpoint.write_text(json.dumps({"width":M,"k":k,"count":count,"bits":bits,"packed":hex(packed)})+"\n")
        total+=sign*packed
    if only_width is not None:
        assert only_width in (k,k+1)
        return
    seq=[Fraction(v,2*s) for v in extract(total,count,bits)]
    f=sp.cancel(recover_from_half(D,seq[:needed],sp.S.Zero))
    nn,dd=map(lambda g:sp.Poly(g,q),sp.fraction(f))
    if dd.eval(0)<0: nn,dd=-nn,-dd
    num,den=coeffs(nn),coeffs(dd)
    assert first_terms(num,den,count-1)==seq
    phi=sp.Poly(q*q+1,q)
    m=0; d=dd
    while d.rem(phi).is_zero:
        d=d.exquo(phi); m+=1
    value=mod_value((1-q**4)**m*f,phi.as_expr())
    other=json.loads((root/f"PairPlane136-mod1{k}.json").read_text())
    assert all(int((nn.eval(x)-v*dd.eval(x))%p)==0 for (p,x),v in zip(other["points"],other["values"]))
    output={"j":1,"k":k,"numerator":num,"denominator":den,"phi4_order":m,
            "normalized":str(value),"prefix_used":needed,"coefficients":[str(v) for v in seq],"bits":bits,
            "independent_samples_mod_agree":len(other["points"])}
    (root/f"Fiber136-R1{k}.json").write_text(json.dumps(output,indent=2)+"\n")
    print("row",k,"normalized pole",m,value,"denominator",sp.factor(dd.as_expr()),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("k",type=int)
    parser.add_argument("--width",type=int,help="Compute one distinct transverse checkpoint.")
    args=parser.parse_args()
    run(args.k,args.width)
