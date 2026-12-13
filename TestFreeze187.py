"""Exact moment interpolation on the continuous reserve; check the two-face
identity in a 2 x 2 x 6 ring by a separate transfer calculation."""
import sympy as s
from math import comb
from itertools import product

def require(test):
    if not test:
        raise AssertionError('Failed exact round 187 check.')

x=s.Symbol('x',real=True)
t=s.Rational(1,5)
Y=1+t*x
lam=t**2*Y
def integral(p):
    poly=s.Poly(s.cancel(p),x)
    return s.cancel(sum(z/(i+1) for (i,),z in poly.terms() if i%2==0))
def dual(a,b,desired):
    rhs=s.Matrix([sum((-1)**(i-j)*comb(i,j)*desired[a+j] for j in range(i+1))/t**i
                  for i in range(b-a+1)])
    gram=s.Matrix(b-a+1,b-a+1,lambda i,j: s.Rational(1,i+j+1) if (i+j)%2==0 else 0)
    coeff=gram.inv()*rhs
    g=Y**(-a)*sum(p*x**k for k,p in enumerate(coeff))
    for i in range(a,b+1):
        require(s.cancel(integral(g*Y**i)-desired[i])==0)
    return g

def reserve():
    a,b=-2,2
    prior=[]
    old=[lam**i for i in range(a,b+1)]
    for trial in [s.Rational(1,2),'grow','lower',s.I/3,-s.Rational(1,2)]:
        Q=s.prod(1-z*lam for z in prior)
        d=len(prior)
        if trial=='grow':
            b+=1
            m={i:int(i==b) for i in range(a,b+1)}
            direction=Q*dual(a,b,m)
            fresh=[lam**(b-d)]
            expected=s.prod(-z for z in prior)*t**(2*b)
        elif trial=='lower':
            a-=1
            m={i:int(i==a) for i in range(a,b+1)}
            direction=Q*dual(a,b,m)
            fresh=[lam**a]
            expected=t**(2*a)
        else:
            z=trial
            block=[z] if z.is_real else [z,s.conjugate(z)]
            b+=len(block)
            m={i:(z*t**2)**(b-i) for i in range(a,b+1)}
            direction=Q*s.prod(1-w*lam for w in block)*dual(a,b,m)
            fresh=[1/(1-w*lam) for w in block]
            expected=(z*t**2)**b*s.prod(1-w/z for w in prior+block[1:])
            prior+=block
        require(expected!=0)
        require(all(integral(direction*f)==0 for f in old+fresh[1:]))
        require(s.cancel(integral(direction*fresh[0])-expected)==0)
        print("new direction",trial,"zero responses",len(old+fresh[1:]),"new response",s.cancel(expected))
        old+=fresh

def ring():
    sites=list(product([-1,1],repeat=4))
    bonds=[(0,1),(2,3),(0,2),(1,3)]
    n=len(sites)
    D=[s.prod(1+t*a[i]*a[j] for i,j in bonds) for a in sites]
    V=s.Matrix(n,n,lambda i,j:s.prod((1+t*b*c)/2 for b,c in zip(sites[i],sites[j])))
    T=V*s.diag(*D)
    C=s.diag(*(a[0]*a[1] for a in sites))
    A=(1+t*t)/(2*t)
    B=(1-t*t)/(2*t)
    weight=s.zeros(n)
    for i,a in enumerate(sites):
        for flags in product([0,1],repeat=2):
            b=tuple(-v if k<2 and flags[k] else v for k,v in enumerate(a))
            j=sites.index(b)
            w=A**(2-sum(flags))*B**sum(flags)
            for k in range(n):
                weight[i,k]+=w*D[j]/D[i]*V[j,k]/V[i,k]
    minus=T.multiply_elementwise(weight.T)
    plus=T.multiply_elementwise(weight)
    L=6
    direct=s.trace(T**L*C*T**(-2)*C*T**2)
    local=s.trace(T**(L-2)*minus*plus)
    require(direct==local)
    print('2x2 free transverse, length 6 periodic, tanh K=1/5, b2+u^2',local/s.trace(T**L))
if __name__=='__main__':
    reserve()
    ring()

