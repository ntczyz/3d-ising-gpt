"""Physical open 2×2×(d+3) stacks vs planar insertions, using integer spin weights."""
from itertools import product
from math import prod
import sympy as sp
edges=(3,12,5,10)
sgn=lambda s,m: (-1)**((s&m).bit_count())
def check(d,ks):
 n=d+3; cap=d+2; states=range(16)
 p=[prod(8+k*sgn(s,e) for k,e in zip(ks,edges)) for s in states]
 c=[sum(p[s]*sgn(s,m) for s in states) for m in states]
 q=c[0]; single=[1,2,4,8]; pairs=[m for m in states if m.bit_count()==2]
 triples=[m for m in states if m.bit_count()==3]
 G=sp.Matrix([[c[i^j] for j in single] for i in single])
 H=sp.Matrix([[c[i^t] for t in triples] for i in single])
 S=sum(c[t]**2 for t in pairs)
 J=sp.Matrix([[sum(c[t]*c[t^i^j] for t in pairs) for j in single] for i in single])
 Jc=q*J-S*G; W=q**2*H*H.T-S*G**2
 B=Jc*G**d+G**d*Jc+sum((G**j*W*G**(d-1-j) for j in range(d)),sp.zeros(4))
 # Coefficient of z^k in each genuine four-bond vertical Boltzmann factor.
 T=[]
 for k in range(5):
  T.append(sp.Matrix([[p[s]*sum(sgn(s^r,m) for m in states if m.bit_count()==k)
                       for r in states] for s in states]))
 def summation(i,j):
  a=[sp.Matrix(p)]+[sp.zeros(16,1) for k in range(cap)]
  for l in range(1,n):
   a=[sum((T[k]*a[h-k] for k in range(min(4,h)+1)),sp.zeros(16,1)) for h in range(cap+1)]
   op=i if l==1 else j if l==d+1 else 0
   if op:
    for col in a:
     for s in states: col[s]*=sgn(s,op)
  return [sum(col) for col in a]
 D=summation(0,0)
 assert D[0]==q**n and D[1]==0
 for i,j in product(range(4),repeat=2):
  a=summation(single[i],single[j])
  assert not any(a[:d]) and a[d+1]==0
  assert a[d]==q**2*(G**(d+1))[i,j]
  assert a[d+2]*D[0]-a[d]*D[2]==B[i,j]*D[0]
 return sp.factor(sp.Rational(B[0,0],q**n)),G*Jc!=Jc*G
if __name__=='__main__':
 for ks in [(1,1,2,2),(1,2,3,4)]:
  for d in (1,2,3): print(ks,d,*check(d,ks))
