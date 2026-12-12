"""Independent symbolic cell calculation. The final decimals only illustrate the exact test."""
import sympy as s
from pathlib import Path
from itertools import product
from math import prod

q,u,x=s.symbols("q u x")
states=list(product((1,-1),repeat=2))
t=(u-1)/(u+1)
D=[1+t*a*b for a,b in states]
V=s.Matrix([[prod((1+t*i*j)/2 for i,j in zip(a,b)) for b in states] for a in states])
C=V*s.diag(*D)*V
M=[s.diag(*(D[k]*V[i,k] for k in range(4)))*C for i in range(4)]
r=t**2*(1-t*t)**2/4
R=u*(u**2-1)**2
raw=[(a/(4*u/(u+1)**8)).applyfunc(s.cancel) for a in M]
assert s.cancel(r*(u+1)**8/(4*u)-R)==0
H=s.Matrix([[u**2,u,u,1],[u,u**2,1,u],[u,1,u**2,u],[1,u,u,u**2]])
assert (raw[0]-s.diag(u**2,1,1,1)*H*s.diag(u,1,1,u)*H).applyfunc(s.expand)==s.zeros(4)
polys=[a.charpoly(x).as_expr() for a in raw]
assert polys[0]==polys[3] and polys[1]==polys[2]
f,g=polys[:2]
assert s.expand(f.subs(x,0)-R**4)==0
assert s.cancel(g-x**4*f.subs(x,R**2/x)/R**4)==0
assert s.expand(f.subs(x,2*R)-16*f.subs(x,R/2)+6*u**2*(u-1)**9*(u+1)**7*(u**4+1))==0
res=q**48-q**40-q**39-q**33+q**32-3*q**31-4*q**30-4*q**29-4*q**28-4*q**27-4*q**26-3*q**25-2*q**24-3*q**23-4*q**22-4*q**21-4*q**20-4*q**19-4*q**18-3*q**17+q**16-q**15-q**9-q**8+1
fac=-q**17*(q-1)*(q**8-1)**4*(q**8+1)**5*(q**9-1)*(q**16-1)**2
assert s.expand(f.subs(x,q*R).subs(u,q**8)-fac*res)==0
poly=s.Poly(res,q)
assert poly.count_roots(1,s.oo)==1
l,h=s.Rational(2846,2329),s.Rational(2279,1865)
assert poly.eval(l)<0<poly.eval(h)
y=s.nsolve(res,q,(l.evalf(),h.evalf()),prec=50)
vals=[]
for i in (0,1):
    e=(D[i].subs(u,3))**s.Rational(1,4)
    P=s.cancel(M[i].subs(u,3)).charpoly(x)
    vals.extend(e.evalf(25)*a for a in P.nroots(n=25))
vals.sort(reverse=True)
z=vals[1]*vals[2]/vals[0]
assert vals[4]<z<vals[3]
report=["Exact symbolic checks passed for all four physical blocks.",
        "Normalized reciprocal polynomial identity verified.",
        "Exactly one real root q>1 by a Sturm count.",
        "Certified q bracket ["+str(l)+", "+str(h)+"].",
        "Decimal illustrations follow.",
        "q = "+str(y),"K = "+str(4*s.log(y)),"t = "+str((y**8-1)/(y**8+1)),
        "t=1/2, one copy per spin-reversal class:",
        *map(str,vals),"second * third / first = "+str(z)]
text="\n".join(report)+"\n"
print(text,end="")
Path(__file__).with_suffix(".txt").write_text(text,encoding="utf-8")

