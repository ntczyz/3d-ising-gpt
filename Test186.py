"""Independent checks. Exact two-site cylinder, integer poles and formal jets.
Uses Python 3 and SymPy. The cylinder is a test of the local interface only.
"""
from itertools import product
import sympy as sp
from sympy import Rational as Q

def check(flag):
    if not flag:
        raise ValueError("round-186 check failed")

def clean(x):
    return sp.expand(sp.radsimp(x))

def cylinder():
    t = Q(1,2)
    spin = list(product([-1,1], repeat=2))
    V = sp.Matrix(4,4,lambda i,j: sp.prod((1+t*a*b)/2 for a,b in zip(spin[i],spin[j])))
    b = sp.Matrix([a*d for a,d in spin])
    chi = sp.diag(*b)
    D = sp.diag(*(1+t*x for x in b))
    L = V*D
    alpha = (5+sp.sqrt(13))/8
    eta = sp.ones(4,1)+2*(alpha-1)*b
    check((L*eta-alpha*eta).applyfunc(clean)==sp.zeros(4,1))
    scale = clean((eta.T*D*eta)[0])
    joint = (sp.diag(*eta)*D*L*sp.diag(*eta)/(scale*alpha)).applyfunc(clean)
    check(clean(sum(joint)-1)==0 and joint==joint.T)
    def avg(U):
        return clean((eta.T*D*U*eta)[0]/scale)
    A, B = (1+t*t)/(2*t), (1-t*t)/(2*t)
    C, S = (1+t*t)/(1-t*t), 2*t/(1-t*t)
    paths = {(3,0):sp.Integer(1)}
    for n in range(5):
        direct = avg(chi * L**(-n) * chi * L**n)
        # Joint two-layer insertion without eta ratios or inverse powers.
        total = 0
        for (mask,flip), weight in paths.items():
            for i,s in enumerate(spin):
                sf = tuple(-x if flip>>k&1 else x for k,x in enumerate(s))
                sign = sp.prod(x for k,x in enumerate(s) if mask>>k&1)
                for j in range(4):
                    total += joint[i,j]*weight*b[i]*sign*V[spin.index(sf),j]/V[i,j]
        check(clean(total-direct)==0)
        if n==1:
            forward=avg(chi*L*chi/alpha)
            vert=clean(sum(joint[i,j]*(x[0]*y[0]+x[1]*y[1])
                           for i,x in enumerate(spin) for j,y in enumerate(spin)))
            check(clean(direct-forward-(4*A*A-2*A*vert))==0)
        out={}
        for (mask,flip),weight in paths.items():
            for change in range(4):
                if change & ~mask:
                    continue
                new = flip^change
                k=change.bit_count()
                w=weight*A**(mask.bit_count()-k)*B**k
                for border,factor in ([(0,C),(3,-S)] if new in (1,2) else [(0,1)]):
                    key=(mask^border,new)
                    out[key]=out.get(key,0)+w*factor
        paths=out
    print("two-site infinite cylinder: inverse orders 0..4, local insertion and b1-c1 OK")

def poles():
    def d(m):
        return m*(m+1)*(2*m+1)//3 - 2*m*m - 2*m + 5
    def p(j):
        return d(j//2)+d((j+1)//2)
    def line(m,j):
        return (2*m*m-2)*(j-2*m)+2*d(m)
    for j in range(8,1201):
        check(6*p(j)==(j-1)**3-(10 if j%2 else 13)*(j-1)+48)
        check(max(line(m,j) for m in range(4,j+2))==p(j)>2*j)
        check(p(2*j-1)-8*p(j)==(10*j-66 if j%2 else 14*j-70))
    print("pole orders 8..1200, parity splitting and positive tail support lines OK")

def jets():
    t=sp.Symbol("t")
    W=t-2*t**3-5*t**5
    f=t+2*t**3+17*t**5
    check(sp.expand(W.subs(t,f)).series(t,0,7).removeO()==t)
    S=t**2+8*t**4+88*t**6
    H=t**8*(1-16*t**2+72*t**4)
    check(sp.expand(S.subs(t,H)-S**8).series(t,0,22).removeO()==-96*t**18-2096*t**20)
    print("inverse series through degree 5 and shell mismatch through degree 20 OK")

if __name__=="__main__":
    print("SymPy",sp.__version__)
    cylinder()
    poles()
    jets()
