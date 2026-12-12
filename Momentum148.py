"""Physical finite Ising graphs vs. all-momentum formulas, plus resolvent tests."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import math
import numpy as np
from scipy.sparse import coo_matrix, eye
from scipy.sparse.linalg import spsolve

X, Y, O = (1,0), (0,1), (0,0)
DIRECTIONS = (X, Y, (-1,0), (0,-1))

def add(x,y):
    return (x[0]+y[0],x[1]+y[1])

def neg(x):
    return (-x[0],-x[1])

def neigh(x):
    return [add(x,d) for d in DIRECTIONS]

def multiply(a,b):
    v = Counter()
    for i,c in a.items():
        for j,d in b.items():
            v[add(i,j)] += c*d
    return v

def physical_axis(n):
    """Lower oriented axis x, upper positive x or y. Covariance, no pair kernel."""
    sites = sorted({X,O,*neigh(X),*neigh(O)})
    masks = {q:1<<i for i,q in enumerate(sites)}
    edges = [masks[q]^masks[p] for q in sites for p in neigh(q) if p in masks and q<p]
    limit = 2*n+2
    rows = np.arange(1<<len(sites))
    by_degree = [[m for m in rows if int(m).bit_count()==k] for k in range(len(sites)+1)]

    @lru_cache(None)
    def partitions(bottom):
        v = np.zeros((len(rows),limit+1),dtype=object)
        v[bottom,0]=1
        for level in range(n+1):
            for h in edges:
                v[:,1:] += v[rows^h,:-1]
            if level==n:
                return v
            for k, indices in enumerate(by_degree[1:],1):
                if k<=limit:
                    v[indices,k:]=v[indices,:limit+1-k]
                v[indices,:k]=0

    def prod(a,b):
        return np.convolve(a,b)[:limit+1]

    lower=masks[X]^masks[O]
    z=partitions(0)[0]
    denom=prod(z,z)
    result=[]
    for axis in (X,Y):
        poss=[O,*DIRECTIONS] if axis==X else [O,X,neg(Y),add(X,neg(Y))]
        for y in poss:
            upper=masks[y]^masks[add(y,axis)]
            num=prod(partitions(lower)[upper],z)-prod(partitions(lower)[0],partitions(0)[upper])
            cov=[]
            for i in range(limit+1):
                cov.append(int(num[i]-sum(cov[j]*denom[i-j] for j in range(i))))
            assert cov[:-3]==[0]*(2*n) and cov[-2]==0
            r=add(add(y,y),add(axis,neg(X)))
            result.append((axis,r,cov[-3],cov[-1]))
    return result

def verify_spin(n):
    # Compute 8 h-h in Laurent polynomials in exp(iP/2) with exact integers.
    raw = [Counter(), Counter()]
    for axis,r,c0,c2 in physical_axis(n):
        for d in (X,neg(X)):
            for e in (axis,neg(axis)):
                u=add(add(r,d),e)
                for v in (u,u[::-1]):    # lower orientations x and y
                    raw[0][v]+=2*c0
                    raw[1][v]+=2*c2
    a,b=Counter([X,neg(X)]),Counter([Y,neg(Y)])
    A,B=multiply(a,a),multiply(b,b)
    H=multiply(A,B)
    J=multiply(A,A)+multiply(B,B)
    for u in set(A+B+J+H) | set(raw[0]) | set(raw[1]):
        N=2*(A[u]+B[u])
        assert raw[0][u]==N
        assert raw[1][u]==(n+1)*(8*H[u]-3*N)+math.comb(n+1,2)*(2*J[u]+16*H[u])
    return {str(u):raw[1][u] for u in sorted(raw[1]) if raw[1][u]}

def path_matrices(P,radius):
    # Directly enumerate the physical paths with their actual centre displacement.
    def phase(d):
        return np.exp(0.5j*np.dot(P,d))
    points=[(x,y) for x in range(-radius,radius+1)
            for y in range(-radius,radius+1) if (x,y)!=O]
    order={q:i for i,q in enumerate(points)}
    w=np.zeros(len(points))
    rows,cols,first,second=[],[],[],[]
    def term(r,s,h,b):
        if s in order:
            rows.append(order[r]); cols.append(order[s])
            first.append(h); second.append(b)
    phases={d:phase(d) for d in DIRECTIONS}
    for r in points:
        if r in DIRECTIONS:
            term(r,r,0,-1)
            w[order[r]]=2*phases[r].real
        for d in DIRECTIONS:
            u=add(r,d)
            if u==O:
                continue
            term(r,u,2*phases[d].real,0)
            for e in DIRECTIONS:
                s=add(u,e)
                if s!=r:
                    term(r,s,0,2*(phases[d]*phases[e]).real)
                if add(r,e)!=O:
                    term(r,s,0,phases[d]*phases[neg(e)])
    def kernel(data):
        M=coo_matrix((data,(rows,cols)),shape=(len(points),len(points))).tocsr()
        assert np.max(np.abs(M.imag.data))<1e-13
        return M.real
    return w,kernel(first),kernel(second),order

def check(P,lam=12,t=0.025,radius=14,grid=128):
    w,A,B,order=path_matrices(P,radius)
    I=eye(len(w))
    v=spsolve(lam*I-A,w)
    raw=np.array([v@w,(w@(A@v))-w@w+v@((B-lam*A)@v)])/8
    z=1-lam*t
    T=I+t*A+t*t*B
    u=spsolve(lam*I-z*A-z*t*B,w)
    exact=(w@(T@u)-t*(w@(T@w)))/8
    p,q=P/2
    a,b=2*np.cos(P/2)
    N=2*(a*a+b*b)
    k=np.arange(grid)*2*np.pi/grid
    x,y=np.cos(k)[:,None],np.cos(k)[None,:]
    delta=-2*(np.sin(k)[:,None]*np.sin(p)+np.sin(k)[None,:]*np.sin(q))
    sym=2*(a*x+b*y)
    g=1/(lam-sym)
    G=g.mean()
    m=lam-1/G
    mp=1-(g*g).mean()/G**2
    hx,hy=(g*x).mean()/G,(g*y).mean()/G
    integral=(delta**2*(g/G-1)**2).mean()
    formula=np.array([m,lam*m/2-5*N/4+(lam**2/4+8)*mp
                      +4*(hx**2+hy**2)-m**2/4+integral])/8
    assert np.max(np.abs(formula-raw))<2e-11
    if abs(a)<1e-13 and abs(b)>1e-13:
        boundary=(lam*m/2-5*b*b/2+(lam**2/4+6)*mp+3*(4-b*b)*m*m/(8*b*b))/8
        assert abs(boundary-raw[1])<2e-11
    # Exact in t for the quadratic effective kernel. Fourier Schur + 2 by 2 contact.
    g0=1/(lam-z*sym-z*t*(.75*sym**2+delta**2-8))
    U=[np.sqrt(2)*x,np.sqrt(2)*y]
    S=np.array([[(g0*r*s).mean()-(g0*r).mean()*(g0*s).mean()/g0.mean()
                 for s in U] for r in U])
    vec=np.array([a,b])
    H=2*(np.eye(2)-np.outer(vec,vec))
    R=np.linalg.solve(np.eye(2)-z*t*S@H,S)
    X0,Y0,det,tz=vec@S@vec,vec@vec,np.linalg.det(S),t*z
    den=1-2*tz*(np.trace(S)-X0)+4*tz**2*(1-Y0)*det
    scalar=(X0-2*tz*Y0*det)/den
    assert abs(scalar-vec@R@vec)<1e-12
    if abs(Y0-1)<1e-12:
        if abs(a*b*(a*a-b*b))<1e-12:
            assert abs(scalar-X0)<1e-14
        else:
            assert abs(scalar-X0)>1e-12
    W=np.sqrt(2)*vec
    T0=np.eye(2)+t*t*(np.outer(vec[::-1],vec[::-1])-3*np.eye(2))
    small=((W@(R-t*np.eye(2))@W)/z-t*(W@T0@W))/8
    assert abs(small-exact)<2e-11
    return {'P_over_pi':(P/np.pi).tolist(),'direct_RC':raw.tolist(),
            'integral_RC':formula.tolist(),'effective_t_direct':exact,
            'effective_t_two_channels':small,
            'shell_scalar_contact_shift':scalar-X0}

if __name__=='__main__':
    data={'spin_8h_laurent_coefficient_t2':{n:verify_spin(n) for n in range(1,7)},
          'lambda':12,'t':.025,'radius':14,'quadrature':128,
          'momentum_tests':[check(np.pi*np.array(s)) for s in
                            [[0,0],[1,0],[1,.5],[1,1],[.2,.4],[.3,-.7],
                             [1,2/3],2*np.arccos(np.array([.6,.8])/2)/np.pi,
                             [2*np.arccos(np.sqrt(1/8))/np.pi]*2]]}
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print(data['momentum_tests'])
