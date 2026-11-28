"""Independent reciprocal folding and certificates for the paired polynomial."""
from pathlib import Path

from flint import nmod_poly
from sympy import factorint
from Certificate77 import lit
from Principal77 import berlekamp_massey,free_sequence


def pair_data(p):
    seq=free_sequence(3,4,p)
    f=nmod_poly(berlekamp_massey(seq,p),p)
    t=5*pow(23,-1,p)%p
    alpha=pow(t,12,p)*pow(1-t*t,17,p)%p
    x=nmod_poly([0,1],p)
    h=x*x+alpha
    rest=f
    g=[0]*289
    for k in reversed(range(289)):
        g[k]=rest[288+k]
        rest-=g[k]*x**(288-k)*h**k
    assert not rest
    return seq,f,nmod_poly(g,p)


def generate():
    out=["import PairProof77","namespace Data78","open Certificate77"]
    for p in (1013,1021,1033):
        seq,f,g=pair_data(p)
        fs=sorted(g.factor()[1],key=lambda a:a[0].degree())
        print(p,[(h.degree(),e) for h,e in fs],flush=True)
        names=[]
        for i,(h,e) in enumerate(fs):
            assert e==1
            n=h.degree()
            rev=nmod_poly(h.coeffs()[::-1],p)
            z=nmod_poly([0,1],p)
            reciprocal=rev.inverse_series_trunc(n)
            checks=[]
            for q in factorint(n):
                j=n//q
                d,inv,_=(pow(z,p**j,h)-z).xgcd(h)
                assert d==1
                checks.append(f"({j},{lit(inv.coeffs())})")
            name=f"p{p}_{i}"
            out.append(f"def {name} : Factor := ⟨{lit(h.coeffs())},{lit(reciprocal.coeffs())},{lit(checks)}⟩")
            names.append(name)
        out.append(f"def fs{p} : Array Factor := {lit(names)}")
        if p==1033:
            den=nmod_poly(f.coeffs()[::-1],p)
            num=(nmod_poly(seq[:576],p)*den).truncate(576)
            d,a,b=num.xgcd(den)
            assert d==1
            out.append(f"def bez1033 : V × V := ({lit(a.coeffs())},{lit(b.coeffs())})")
    out.append("end Data78")
    Path(__file__).with_name("Data78.lean").write_text("\n".join(out)+"\n",encoding="utf8")


if __name__=="__main__": generate()
