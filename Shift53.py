from Channel52 import clean,symmetric_power
from sympy import Matrix,I,eye,Rational as Q
h=(3+4*I)/5;y=Q(7,25)
site=lambda d:Matrix([[1,1],[d*y,d]])
a=clean((1+h*h)/(1+I));b=I*a
U=Matrix([[1,1],[a-1,b-1]])
diag=[clean(a**(4-j)*b**j) for j in range(5)]
s=diag[0]
A=Matrix.diag(*diag)
B=(h*h*symmetric_power((U.inv()*site(h)*U).applyfunc(clean))).applyfunc(clean)
L=(s*eye(5)-B).inv().applyfunc(clean)
H=(A*L*B).applyfunc(clean);Hp=(-A*L**2*B).applyfunc(clean)
slopes=[];curves=[]
for j in (0,4):
    slope=H[j,j]
    curve=clean(slope*Hp[j,j]+sum(H[j,k]*H[k,j]/(s-diag[k]) for k in (1,2,3)))
    slopes.append(clean(slope/s));curves.append(clean(curve/s))
assert clean(sum(slopes))==-1 and clean(sum(curves)+slopes[0]*slopes[1])==0
print(slopes,curves)
