from pathlib import Path
from Root97 import fmpz_mat  # loads the same FLINT runtime as the exact orbit computation
from flint import nmod_poly
from sympy import factorint


def certificates():
    result=[]
    for line in Path(__file__).with_name("Root97.csv").read_text().splitlines():
        n,p,*cs=map(int,line.split())
        f=nmod_poly(cs,p)
        x=nmod_poly([0,1],p)
        d=f.degree()
        targets={d//j for j in factorint(d)}
        h=x
        for k in range(1,d+1):
            h=h.pow_mod(p,f)
            if k in targets:
                gcd,inv,_=(h-x).xgcd(f)
                assert gcd==1 and ((h-x)*inv)%f==1
                result.append(" ".join(map(str,[n,k,*[int(inv[j]) for j in range(d)]])))
        assert h==x
    output="\n".join(result)+"\n"
    file=Path(__file__).with_name("Inverse97.csv")
    if file.exists(): assert file.read_text()==output
    else: file.write_text(output,encoding="ascii")


if __name__=="__main__": certificates()
