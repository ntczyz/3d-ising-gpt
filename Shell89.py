"""Convert the exact two-point coefficient rows to the odd-band shell residual."""
from pathlib import Path

from sympy import expand, symbols, symmetrize
from Harmonic87 import spectrum


def calculate(path,order=12):
    rows={}
    for line in Path(path).read_text(encoding="utf-8-sig").splitlines():
        d,a,b,*vals=map(int,line.split(","))
        assert len(vals)==order+1 and (d,a,b) not in rows
        rows[d,a,b]=vals
    def source(d,n,offsets):
        return {(a,b):rows[d,a,b] for a,b in offsets}
    x,y,s,b=symbols("x y s b")
    d=order//2
    lo,hi=(spectrum(n,order,source) for n in (d,d+1))
    bands=[]
    e=[]
    for j,p in enumerate(hi):
        for k in range(1,j+1):
            p-=lo[k]*bands[j-k]
        bands.append(p)
        sym,rest,repl=symmetrize(p.as_expr(),[x,y],formal=True)
        assert rest==0
        e.append(sym.subs({repl[0][0]:s,repl[1][0]:b}))
    inv=[1]
    for j in range(1,order+1):
        inv.append(expand(-sum(e[k]*inv[j-k] for k in range(1,j+1))))
    u=[expand(q+(e[j-2] if j>=2 else 0)) for j,q in enumerate(inv)]
    def at(j):
        return u[j] if j>=0 else 0
    m=[1,0,5,0,16,0,136,0,1400,0,17952,0]
    for j in range(order+1):
        r=at(j)+(s if j==1 else 0)
        for k,c in [(8,16),(10,320),(12,5608)]:
            r+=c*(s*at(j-k+1)+(b if j==k else 0))
        for k,c in [(9,8),(11,208)]:
            r+=c*b*at(j-k+1)
        r=expand(r)
        if j<len(m):
            assert r==m[j],(j,r)
        print(j,e[j],r)


if __name__ == "__main__":
    calculate(Path(__file__).with_name("Shell89.csv"))
