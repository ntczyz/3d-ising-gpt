"""Independent symbolic characteristic polynomial from original 16 spin configurations."""
import sympy as sp
def orbit(s):
 for j,r in enumerate(((0,15),(5,10),(3,12),(6,9),(1,2,4,8,14,13,11,7))):
  if s in r:return j
def miss(s,i,j):return ((s>>i)^(s>>j))&1
a,b,q,p=sp.symbols("a b q p")
def mat(s,t):
 return a**(miss(t,0,1)+miss(t,2,3))*b**(miss(t,0,2)+miss(t,1,3))*q**((s^t).bit_count())
def row(s):
 return [sum(mat(s,t) for t in range(16) if orbit(t)==j) for j in range(5)]
K=sp.Matrix([row(s) for s in (0,5,3,6,1)])
for s in range(16):assert K.row(orbit(s))==sp.Matrix([row(s)])
h=a*b
r=h*(1-q**2)**2
S=(1+q**4)*(1+a**2)*(1+b**2)+8*q**2*h
P=(1-q**4)**2*(a**2+b**2)*(1+h**2)+4*q**2*(1-q**2)**2*h*(1+a**2)*(1+b**2)
candidate=(p-r)*((p**2+r**2)**2-S*p*(p**2+r**2)+P*p**2)
assert sp.Poly(K.charpoly(p).as_expr()-candidate,p,a,b,q).is_zero
print("The 16-state orbit rows and five-dimensional characteristic polynomial match symbolically.")
