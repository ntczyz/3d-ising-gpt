"""Symbolically sum the binomial formula of Plane189 over all radii
at the first vertical degree s. Optional SymPy derivation, no input data.
The bivariate answer is rational in two Catalan variables.
"""
import sympy as sp
h,z=sp.symbols('h z')
def euler(f):return h*(1+h)/(1-h)*sp.diff(f,h)
def mark(f):return z*sp.diff(f,z)
def plus(A,a0,a1,a2):
    return (z**2+z+1/z+1/z**2)*A+(z-1-1/z)*a1-a2+(z+z**2)*a0
def parts():
    x=h/(1+h)**2
    y=z/(1+z)**2
    B=(1+h)/(1-h)
    J=(1+z)/(1-z)
    N0=sp.factor(x/(1-x))
    N1=sp.factor(euler(N0))
    N2=sp.factor(euler(N1))
    N3=sp.factor(euler(N2))
    A0,A1,A2=B-1,B*h,B*h**2
    W0,W1,W2=(B-1)**2,2*(B-1)*A1,2*(2*B-1)*A2
    A=B*h*z/(1-h*z)
    W=2*B*mark(A)-2*A
    Q=x*(1+z)/(1-x*(1+z))
    P=(1+z)*Q
    off=(P-N0-z*(N1+N0))/z
    T=plus(A,A0,A1,A2)-z*P+euler(P-N0+off+z*N0)
    T0=2*(A1+A2)+4*N1+2*N2
    D=2*(A/x-z)+off+z*N0
    L=Q-N0
    E=2*(euler(L)-L-(L-z*N1)/z)
    V=(L-z*N1)/z**2
    C=2*(euler(euler(Q))-euler(Q)-mark(L/z)-mark(V)-V)
    E1=C0=N2-N1
    C1=(4*N3-3*N2-N1)/3
    U=plus(W,W0,W1,W2)-(z+z**2)*E+(z+2+1/z)*C+(z-2-1/z)*C0-C1
    terminal=10*(A2+N2)+2*(A0-N0)+4*(A1+N1)+2*(W2+C1)
    diagonal=2*(T0*(J**2-J)-2*N1*y/(1-y))
    g1=-4*(6*A0-2*N0+10*A1+8*N1)-2*(2*W0+4*W1+4*E1)
    g2=-4*(2*A0-2*N0)-4*W0
    offdiag=4*(U+D+(5+J**2-J)*T+2*J*mark(T))
    return dict(first=-4*z,last=terminal,diagonal=diagonal,
               adjacent=g1*z,next=g2*z**2,offdiag=offdiag)
def summed():
    return sp.factor(sum(sp.factor(sp.together(p.subs(z,h))) for p in parts().values()))
if __name__=='__main__':
    for key,p in parts().items():print(key,sp.factor(sp.together(p.subs(z,h))),flush=True)
    F=summed()
    print('F',F)
    print('partial',sp.apart(F,h))
    print('check',sp.series(F.subs(h,(1-sp.sqrt(1-4*z))/(2*z)-1)*4,z,0,10))
