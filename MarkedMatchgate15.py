"""Independent enumeration and full-interval polynomial positivity checks."""
from math import comb,log1p,tanh
from collections import Counter
from sympy import Poly,expand,symbols
t,x=symbols('t x')
terms=[(0,0)]
for i in range(8):
    for j in range(3):
        if not i>>j&1:
            e=(1<<i)|(1<<(i+(1<<j)))
            terms += [(m^e,k+1) for m,k in terms]
table=Counter(terms)
def H(*ports):
    mask=sum(1<<i for i in ports)
    return sum(table[mask,k]*t**k for k in range(13))
a,b,c,d=(0,3,7,4)
delta=expand(H()*H(a,b,c,d)-H(a,b)*H(c,d)+H(a,c)*H(b,d)-H(a,d)*H(b,c))
h0=1+6*x**2+16*x**3+9*x**4
h4=x*(1+x)**2*(x**2+6*x+1)
D=4*x**3*(1-x)**6
assert expand(delta-D.subs(x,t**2))==0
assert expand(H()-h0.subs(x,t**2))==0
assert expand(H(a,b,c,d)-h4.subs(x,t**2))==0
gap=Poly(expand(h0*h4-88*D),x).exquo(Poly(x,x))
for lo,hi in [(0,4),(4,29)]:
    coef=[sum(int(gap.nth(i))*29**(8-i)*sum(comb(i,h)*lo**(i-h)*hi**h*comb(8-i,k-h)
          for h in range(i+1) if 0<=k-h<=8-i) for i in range(9)) for k in range(9)]
    assert min(coef)>0
v=tanh(.221654626)**2
e=float((D/(h0*h4-D)).subs(x,v))
print("test point",e,log1p(e)/4,"uniform",log1p(1/87)/4)
