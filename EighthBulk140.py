"""Fresh bivariate open-box calculation. No saved vacuum eigenvalue or pole data as input."""
from math import comb
from pathlib import Path
import json
import sympy as s


def longitudinal_box(a,b,hx,hy,length):
    """For each open height, log of the complete even-graph polynomial in one transverse grade."""
    if a==0 or b==0:
        return [[0]*(length+1) for _ in range(length+2)]
    edges = [(1,0,(1<<i)^(1<<(i+1))) for i in range(a*b) if (i+1)%a]
    edges += [(0,1,(1<<i)^(1<<(i+a))) for i in range(a*(b-1))]
    total=(length+1)*len(edges)
    bits=max(comb(total,j).bit_length() for j in range(1+min(total,hx+hy)))+1
    digit=(1<<bits)-1
    cutoff=(1<<(bits*(length+1)))-1
    grades=[(x,y) for x in range(hx+1) for y in range(hy+1)]
    state={g:{} for g in grades}
    state[0,0][0]=1
    rows=[[0]*(length+1)]
    for _ in range(length+1):
        for dx,dy,e in edges:
            for x,y in reversed(grades):
                if x<dx or y<dy:
                    continue
                dst=state[x,y]
                radius=2*(hx+hy-x-y)
                for mask,w in state[x-dx,y-dy].items():
                    m=mask^e
                    if m.bit_count()<=radius:
                        dst[m]=dst.get(m,0)+w
        z={(x//2,y//2):[(state[x,y].get(0,0)>>(bits*j)) & digit for j in range(length+1)]
           for x,y in grades if x%2==0 and y%2==0}
        # Euler derivative (x∂x+y∂y) log Z, taken before any truncation to a seam profile.
        g={}
        for x,y in sorted(z,key=sum):
            if x+y==0:
                continue
            coeff=[(x+y)*v for v in z[x,y]]
            for (i,k),base in g.items():
                if i>x or k>y:
                    continue
                rest=z[x-i,y-k]
                for t,w in enumerate(rest):
                    if w:
                        for j in range(t,length+1):
                            coeff[j]-=base[j-t]*w
            g[x,y]=coeff
        rows.append([s.Rational(v,(hx+hy)//2) for v in g[hx//2,hy//2]])
        for grade,lookup in state.items():
            state[grade]={m:t for m,v in lookup.items()
                          if (t:=(v << (bits*(m.bit_count()//2))) & cutoff)}
    return rows


def report(px,py):
    h=2*(px+py)
    u,x=s.symbols("u x")
    common=s.Poly(s.prod(s.cyclotomic_poly(d,u)**(h-2*d+1)
                  for d in range(1,h//2+1)),u)
    order=common.degree()+2
    data=[0]*(order+1)
    for i in (0,1):
        for j in (0,1):
            table=longitudinal_box(px+1-i,py+1-j,2*px,2*py,order)
            for n in range(order+1):
                data[n]+=(-1)**(i+j)*(table[n+1][n]-table[n][n])
    coeff=[sum(data[n-i]*common.nth(i) for i in range(min(n,common.degree())+1))
           for n in range(order+1)]
    assert coeff[-2:]==[0,0]
    f=s.factor(sum(c*u**i for i,c in enumerate(coeff))/common.as_expr())
    # Separate the dimensionless local coordinate x=1+u from 1-u^2.
    polar=s.series(f.subs(u,x-1),x,0,0).removeO().expand()
    return dict(raw=list(map(str,data)), function=str(f),
                poles=[str(polar.coeff(x,-j)) for j in (3,2,1)])


if __name__=="__main__":
    samples={f"{x},{n-x}":report(x,n-x) for n in (3,4) for x in range(n//2+1)}
    print({key:value["poles"] for key,value in samples.items()})
    Path(__file__).with_suffix(".json").write_text(json.dumps(samples,indent=2)+"\n")
