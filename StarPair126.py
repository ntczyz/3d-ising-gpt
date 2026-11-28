"""Recover the symmetric four moments from the true eight relative-spin states."""
from itertools import product
from math import prod
import sympy as s
x,w,v,p=s.symbols("x w v p")
a=v*w;b=w*w;t=x*x
rows=tuple(product((-1,1),repeat=3))
def chi(r,m):return prod(r[j] for j in range(3) if m>>j&1)
# First average over the center-column crossing spin η, then over the uniform output reference measure.
T=s.Matrix([[s.expand(prod(1+x*rr for rr in out)*sum((1+v*g)*prod(1+g*w*l*r for l,r in zip(out,inp)) for g in (-1,1))/16) for inp in rows] for out in rows])
L=s.Matrix(4,8,lambda k,i: chi(rows[i],(1<<k)-1))
R=s.Matrix(8,4,lambda i,j:s.Rational(sum(chi(rows[i],m) for m in range(8) if m.bit_count()==j),8))
M=(L*T*R).applyfunc(s.expand)
C=a*b*(1-t)**3
S=(1+a)*(1+b)+2*t*(a+b)
P=(1-t)*((a+b)*(1+a*b)+3*t*b*(1+a)**2)
assert s.Poly(M.charpoly(p).as_expr()-((p*p+C)**2-S*p*(p*p+C)+P*p*p),p,w,v,x).is_zero
assert s.Poly(S*S-4*P-((1+a*b-(1+2*t)*(a+b))**2+12*t*a*(1-b)**2+12*t*t*b*(1+a)**2),w,v,x).is_zero
print("center-spin sum, 8-state Walsh projection, determinant and discriminant agree.")
