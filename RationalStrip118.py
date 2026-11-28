import sympy as S
from functools import lru_cache
R=S.Rational
a,b=R(13,20),R(5,16)
pi=R(13,17)
z=S.symbols('z')
def coeff(A,B,p,d):
    f=A*z/(1-A*z)
    for _ in range(d-1):
        v=f.subs(z,A)
        u=A*z/(1-A*z); h=B*z/(1-B*z)
        f=S.cancel(p*(z*(v-f)/(A-z)+u*f)+(R(1,2)-p)*(h*v+(u-h)*f.subs(z,A*B*z))-u*v/2)
    return f.subs(z,A)
if __name__=='__main__':
    for d in range(1,6):
        v,w=coeff(a,b,pi,d),coeff(b,a,1-pi,d)
        print(d, 'same',2**(d-2)*(v+w) if d>1 else (v+w)/2,'opposite',2**(d-2)*(v-w) if d>1 else (v-w)/2,flush=True)
