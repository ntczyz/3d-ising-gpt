"""Exact directional mixed coefficient from one of four equivalent transverse quadrants."""
from itertools import product,combinations
from sympy import QQ,symbols,factor,cancel,Poly
from sympy.polys.fields import field
F,x=field('x',QQ)
degrees=sorted(product(range(3),repeat=2), key=sum)
h={}
for a,b in degrees:
 cs=[]
 for ys in combinations((3,12),a):
  for zs in combinations((5,10),b):
   mask=0
   for f in ys+zs:mask^=f
   cs.append(mask)
 h[a,b]=cs
powers=[x**s.bit_count() for s in range(16)]
def zero():return [F.zero]*16
def acts(p,a,b):
 u=zero()
 for s in range(16):
  val=p[s]*powers[s]
  if not val:continue
  for f in h[a,b]:u[s^f]+=val
 return u
def eig():
 v={};lam={}
 for a,b in degrees:
  if a==b==0:
   v[a,b]=[F.one]+zero()[1:];lam[a,b]=F.one;continue
  u=zero()
  for i,j in degrees[1:]:
   if i<=a and j<=b:
    w=acts(v[a-i,b-j],i,j)
    u=[s+t for s,t in zip(u,w)]
    if (i,j)!=(a,b):
     u=[s-lam[i,j]*t for s,t in zip(u,v[a-i,b-j])]
  lam[a,b]=u[0]
  v[a,b]=[F.zero]+[u[k]/(1-powers[k]) for k in range(1,16)]
 return v,lam
def mul(p,q):
 return {(a,b):sum(p[i,j]*q[a-i,b-j] for i,j in degrees if i<=a and j<=b) for a,b in degrees}
def inv(p):
 out={}
 for a,b in degrees:
  out[a,b]=((1 if a==b==0 else 0)-sum(p[i,j]*out[a-i,b-j] for i,j in degrees[1:] if i<=a and j<=b))/p[0,0]
 return out
def dot(p,q):
 return {(a,b):sum(sum(e*f for e,f in zip(p[i,j],q[a-i,b-j])) for i,j in degrees if i<=a and j<=b) for a,b in degrees}
def endpoint(p):return {k:[u[i^1] for i in range(16)] for k,u in p.items()}
def advance(p):
 out={}
 for a,b in degrees:
  cols=[acts(p[a-i,b-j],i,j) for i,j in degrees if i<=a and j<=b]
  out[a,b]=[sum(es) for es in zip(*cols)]
 return out
def compute(maxd):
 v,lam=eig()
 w={k:[a*b for a,b in zip(u,powers)] for k,u in v.items()}
 norm=inv(dot(w,v)); lami=inv(lam); u=endpoint(v); left=endpoint(w)
 values=[]
 for d in range(maxd+1):
  values.append(4*mul(dot(left,u),norm)[2,2])
  if d<maxd: u=advance(u);norm=mul(norm,lami)
 return values

if __name__=='__main__':
 values=compute(11)
 xx,s=symbols('x s')
 den=Poly((1-s*xx)**5*(1-s*xx**3)**3*(1-s*xx**5),s)
 ps=[]
 for d in range(len(values)):
  y=sum(values[d-j]*F.from_expr(den.nth(j)) for j in range(min(d,den.degree())+1))
  ps.append(y.as_expr())
  print('s^',d,'numerator:',factor(ps[-1]),flush=True)
 print(factor(sum(b*s**i for i,b in enumerate(ps))/den.as_expr()),flush=True)
 rr=xx**2; uu=s*xx
 P=4*rr**2+13*rr+4-(7*rr**3+30*rr**2+45*rr+2)*uu+(rr**4+27*rr**3+70*rr**2+27*rr+1)*uu**2-(2*rr**4+45*rr**3+30*rr**2+7*rr)*uu**3+rr**2*(4*rr**2+13*rr+4)*uu**4
 expected=8*uu*P/((1-rr)**3*(1-uu)**5*(1-rr*uu))
 assert cancel(expected-sum(b*s**i for i,b in enumerate(ps))/den.as_expr())==0
