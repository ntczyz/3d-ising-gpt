"""Boundary seam recurrence against rational finite strips and the true longitudinal spin spectrum."""
from itertools import product
from math import prod
from pathlib import Path
import json
import numpy as np
import sympy as sp


def finite_check(vertical,horizontal,H):
    histories = list(product((-1,1),repeat=H))
    X = sp.Matrix(histories)
    bare = lambda v:sp.Matrix(H,H,lambda i,j:v**abs(i-j))
    signed = lambda c:sp.Matrix(H,H,lambda i,j:sp.sign(j-i)*c[i,j])
    weight = lambda v:sp.diag(*(prod(1+v*x*y for x,y in zip(s,s[1:])) for s in histories))
    J = weight(vertical[0])
    C = bare(vertical[0])
    S = signed(C)
    for step,(v,t) in enumerate(zip(vertical[1:],horizontal),start=2):
        # Direct ordinary spins, independent of Pfaffian or seam reduction.
        P = sp.Matrix([[prod(1+t*x*y for x,y in zip(a,b)) for b in histories] for a in histories])
        J = J*P*weight(v)
        Z = sum(J)
        C0,T0 = bare(v),signed(bare(v))
        M = (sp.eye(H)-t*t*T0*S).inv()
        C,S = t*C*M*C0,T0+t*t*C0.T*S*M*C0
        assert C == X.T*J*X/Z
        right = sp.diag(*sp.ones(1,len(histories))*J)
        assert S == signed(X.T*right*X/Z)


def actual_spectrum(vertical,horizontal,theta):
    states = np.array(list(product((-1,1),repeat=len(vertical))))
    T = np.prod(1+states[:,None,:]*states[None,:,:]*np.array(vertical),axis=-1)
    horizontal_weight = np.prod(1+states[:,:-1]*states[:,1:]*np.asarray(horizontal),axis=1)
    root = np.sqrt(horizontal_weight)
    M = root[:,None]*T*root[None,:]
    ev,V = np.linalg.eigh(M)
    r = ev[:-1]/ev[-1]
    left = V[:,:-1].T@(states[:,0]*V[:,-1])
    right = V[:,:-1].T@(states[:,-1]*V[:,-1])
    d = 1+r*r-2*r*np.cos(theta)
    return sum(left*right*(1-r*r)/d),sum(right*right*2*r*np.sin(theta)/d)


def glue(vertical,horizontal,theta):
    def one(v):
        d = 1+v*v-2*v*np.cos(theta)
        return (1-v*v)/d,2*v*np.sin(theta)/d
    C,S = one(vertical[0])
    for v,t in zip(vertical[1:],horizontal):
        P,b = one(v)
        d = 1+t*t*b*S
        C,S = t*P*C/d,b+t*t*P*P*S/d
    return C,S


def exact_infinite(W,t,v,cost,sint):
    """Certify Fourier values at the true Perron root, without floating-point eigensolvers."""
    x = sp.Symbol("x")
    masks = [3<<j for j in range(W-1)]
    E = [i for i in range(1<<W) if i.bit_count()%2==0]
    O = [i for i in range(1<<W) if i.bit_count()%2]
    coeff = {0:sp.S.One}
    for e in masks:
        coeff = {j:coeff.get(j,0)+t*coeff.get(j^e,0) for j in coeff.keys()|{k^e for k in coeff}}
    def transfer(states):
        return sp.Matrix([[v**i.bit_count()*coeff.get(i^j,0) for j in states] for i in states])
    even,odd = transfer(E),transfer(O)
    unit = sp.eye(len(E))
    vacuum = unit*x-even
    polynomial = sp.Poly(even.charpoly(x).as_expr(),x)
    roots = [(interval,p) for p,e in polynomial.factor_list()[1]
             for interval,mult in p.intervals(eps=sp.Rational(1,10000))]
    roots.sort(key=lambda pair:pair[0][0])
    interval,factor = roots[-1]
    assert all(prior[0][1]<interval[0] for prior in roots[:-1])
    adj = vacuum.adjugate()
    denominator = unit*x**2-2*x*cost*odd+odd*odd
    root_den = sp.Poly(denominator.det()*polynomial.diff().as_expr(),x)
    assert factor.gcd(root_den).degree()==0
    P = (1-v*v)/(1+v*v-2*v*cost)
    b = 2*v*sint/(1+v*v-2*v*cost)
    C,S = P,b
    for _ in range(W-1):
        d = 1+t*t*b*S
        C,S = t*P*C/d,b+t*t*P*P*S/d
    port = lambda k:sp.Matrix([[int(i^(1<<k)==j) for j in O] for i in E])
    left,right = port(0),port(W-1)
    for expected,mark,obs in [(C,left,unit*x*x-odd*odd),(S,right,2*x*sint*odd)]:
        num = sp.Poly(sp.trace(adj*mark*obs*denominator.adjugate()*right.T),x)
        assert (num-expected*root_den).rem(factor).is_zero
    return dict(W=W,C=str(C),S=str(S),Perron_factor=str(factor.as_expr()),
                isolating_interval=list(map(str,interval)))


if __name__=="__main__":
    Q = sp.Rational
    vertical,horizontal = [Q(1,2),Q(1,3),Q(3,7),Q(1,4)],[Q(2,5),Q(3,8),Q(1,6)]
    for H in (2,3,4):
        finite_check(vertical,horizontal,H)
    cases = [([0.5]*W,[9/16]*(W-1)) for W in range(1,6)]
    cases.append((list(map(float,vertical)),list(map(float,horizontal))))
    errors,rows = [],[]
    for vs,ts in cases:
        values = []
        for theta in (0.,0.2,0.75,np.pi/2,np.pi):
            true = actual_spectrum(vs,ts,theta)
            result = glue(vs,ts,theta)
            errors.append(max(abs(a-b) for a,b in zip(true,result)))
            values.append(dict(theta=theta,cross=float(true[0]),boundary_sine=float(true[1])))
        rows.append(dict(vertical=vs,horizontal=ts,comparisons=values))
    assert max(errors)<2e-10
    certified = [exact_infinite(W,Q(9,16),Q(1,2),Q(3,5),Q(4,5)) for W in (1,2,3)]
    out = dict(exact_free_height_checks=9,exact_infinite_Perron=certified,
               spectral_comparisons=len(errors),max_error=max(errors),cases=rows)
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("Exact rational seam/physical matrices: 9. Spectral pairs:",len(errors),"max error:",max(errors))
    print(certified)
