"""Extract all transverse coefficients, then test the fitted cubic surface."""
from sympy import expand, symbols, symmetrize
from Harmonic87 import spectrum
from Cuts88 import plane_series


def extract(order):
    x,y,s,b=symbols('x y s b')
    d=order//2
    lo,hi=(spectrum(n,order,plane_series) for n in (d,d+1))
    bands=[]
    for j,p in enumerate(hi):
        for k in range(1,j+1):
            p-=lo[k]*bands[j-k]
        bands.append(p)
    e=[]
    for p in bands:
        sym,r,subs=symmetrize(p.as_expr(),[x,y],formal=True)
        assert r==0
        e.append(sym.subs({subs[0][0]:s,subs[1][0]:b}))
    inv=[1]
    for j in range(1,order+1):
        inv.append(expand(-sum(e[k]*inv[j-k] for k in range(1,j+1))))
    # u=t*X. Dividing out the coefficient of t*I1 fixes the normalization.
    u=[expand(v+(e[j-2] if j>=2 else 0)) for j,v in enumerate(inv)]
    get=lambda j: u[j] if j>=0 else 0
    for j in range(order+1):
        residual=expand(u[j]+(s if j==1 else 0)
                        +16*(s*get(j-7)+(b if j==8 else 0))
                        +320*(s*get(j-9)+(b if j==10 else 0))
                        +8*b*get(j-8))
        print(j,e[j],residual,flush=True)


if __name__=='__main__':
    import sys
    extract(int(sys.argv[1]) if len(sys.argv)>1 else 10)
