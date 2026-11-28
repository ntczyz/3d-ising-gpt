"""Exact Perron-sector polynomials at exp(K)=5/4 using orbit sums and FLINT."""
from itertools import product
from pathlib import Path
from tempfile import gettempdir
import sys
sys.path.append(str(Path(gettempdir())/"ising-flint97"))
from flint import fmpz_mat
from Growth97 import kernels


def orbits(n):
    N=1<<n
    def rot(i): return ((i<<1)&(N-1))+(i>>(n-1))
    rev=[int(f"{i:0{n}b}"[::-1],2) for i in range(N)]
    seen=set()
    result=[]
    for a,b in product(range(N),repeat=2):
        if (a,b) in seen: continue
        orbit=set()
        x,y=a,b
        for _ in range(n):
            for i,j in ((x,y),(rev[x],rev[y])):
                for k,l in ((i,j),(j,i)):
                    orbit.update(((k,l),(N-1-k,N-1-l)))
            x,y=rot(x),rot(y)
        seen.update(orbit)
        result.append(sorted(orbit))
    return result


def run(n):
    M,D=kernels(n)
    blocks=orbits(n)
    matrix=[]
    for block in blocks:
        a,b=block[0]
        matrix.append([sum(M[a,c]*M[b,d]*D[c,d] for c,d in target) for target in blocks])
    poly=fmpz_mat(matrix).charpoly()
    _,factors=poly.factor()
    positive=[]
    for f,e in factors:
        if f.degree()>1 or f[0]<0: positive.append(f)
    print(n,"orbit dimension",len(blocks),"factors",[(f.degree(),e) for f,e in factors],flush=True)
    # An exact Collatz enclosure of the positive Perron root of the integer matrix.
    v=[1]*len(blocks)
    from fractions import Fraction
    for _ in range(14):
        w=[sum(a*x for a,x in zip(row,v)) for row in matrix]
        bounds=[Fraction(a,b) for a,b in zip(w,v)]
        v=w
    lo,hi=min(bounds),max(bounds)
    def sign_at(f,x):
        a,b=x.numerator,x.denominator
        val=int(f.leading_coefficient())
        mult=1
        for j in reversed(range(f.degree())):
            mult*=b
            val=val*a+int(f[j])*mult
        return (val>0)-(val<0)
    # All eigenvalues of this restriction are real by symmetry in the
    # simultaneous translation-zero sector. Eliminate other factors by a
    # strictly positive Taylor expansion to the right of the lower endpoint.
    candidates=[]
    for f in positive:
        g=f
        while g.degree()>=0 and sign_at(g,lo)>0: g=g.derivative()
        if g.degree()>=0: candidates.append(f)
    assert len(candidates)==1 and sign_at(candidates[0],lo)*sign_at(candidates[0],hi)<=0
    print("Perron minimal degree",candidates[0].degree(),flush=True)
    record=Path(__file__).with_suffix(".csv")
    if record.exists():
        for line in record.read_text().splitlines():
            size,p,*cs=map(int,line.split())
            if size==n: assert [int(a)%p for a in candidates[0]]==cs
    return candidates[0]


if __name__=="__main__":
    if "--export" in sys.argv:
        out=[]
        for n in range(2,8):
            f=run(n)
            out.append(f"n={n}  Y=20^(5*n)*lambda  degree={f.degree()}  ascending coefficients")
            out.extend(str(c) for c in f)
        data="\n".join(out)+"\n"
        path=Path(__file__).with_name("Perron97.txt")
        if path.exists(): assert path.read_text()==data
        else: path.write_text(data,encoding="ascii")
    else:
        for arg in sys.argv[1:] or ["2","3","4","5"]: run(int(arg))
