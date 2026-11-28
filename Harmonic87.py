"""Entire transverse Fourier polynomial, with exact integer coefficients."""
from sympy import Poly, symbols, symmetrize
from Cubic85 import plane_series


def spectrum(d,order,source=plane_series):
    x,y = symbols('x y')
    coords = [(a,b) for a in range(order+1) for b in range(a+1) if a+b<=order]
    raw = source(d,order,coords)
    def cosines(v):
        # Sum exp(+i n p)+exp(-i n p), except the zero shift occurs once.
        polys = [Poly(2,x,y),Poly(v,x,y)]
        for _ in range(2,order+1):
            polys.append(v*polys[-1]-polys[-2])
        polys[0] = Poly(1,x,y)
        return polys
    px,py = cosines(x),cosines(y)
    row = [Poly(0,x,y) for j in range(order+1)]
    for (a,b),values in raw.items():
        orbit = px[a]*py[b]
        if a!=b:
            orbit += px[b]*py[a]
        for j,c in enumerate(values):
            if c:
                row[j] += orbit*c
    return row


if __name__=="__main__":
    x,y,s,b=symbols('x y s b')
    lower,upper = (spectrum(d,9) for d in (4,5))
    result=[]
    for j,p in enumerate(upper):
        for k in range(1,j+1):
            p-=lower[k]*result[j-k]
        result.append(p)
        symmetric,remainder,subs=symmetrize(p.as_expr(),[x,y],formal=True)
        assert remainder==0
        print(j,symmetric.subs({subs[0][0]:s,subs[1][0]:b}),flush=True)
