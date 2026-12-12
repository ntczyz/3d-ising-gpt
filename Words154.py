"""The physical triangular table and parity-resolved certificates."""
from Fold150Return import (
    shapes, transfer, pinning, integer_matrix, alpha_interval,
    F, np, eigh, brentq, log, exp, tanh, Path, json
)
from math import cosh
from Words153 import layer, SCALE


def grid(X, t, m):
    """Valid on either dense physical matrices or vectors of eigenvalues."""
    row = [t**j*X for j in range(m+1)]
    for _ in range(m):
        out = []
        for a,b in zip(row[:-1],row[1:]):
            d = (a-b)/2
            c = (a+b)/2+(d@d if d.ndim == 2 else d*d)
            out.append(c)
        row = out
    return row[0]


def make_eval(T,t):
    vals, Q = eigh(T)
    def kernel(z, m):
        with np.errstate(over='ignore',invalid='ignore'):
            w = grid(z*vals,t,m)
        if not np.all(np.isfinite(w)):
            return None, float('inf')
        U = (Q*w[None,:])@Q.T
        return (U+U.T)/2, float(w[-1])
    return vals, Q, kernel


def root(T,route,m,kernel):
    def eq(z):
        U,u = kernel(z,m)
        if U is None or u>1e8:
            return 1.
        for y,n in route:
            B = U[np.ix_(y,n)]
            U = U[np.ix_(y,y)] + B@B.T
            if U[0,0] > 2:
                return 1.
        return float(U[0,0])-1
    hi = 1/float(T.sum(axis=1).max())
    while eq(hi)<0:
        hi *= 1.2
    return float(brentq(eq,0.,hi,xtol=1e-26,rtol=1e-15))


def sample(name,K,ms):
    T, alpha = transfer(shapes[name],K)
    n = len(shapes[name])
    route,D,_ = pinning(shapes[name],'lex','plus')
    vals,Q,kernel = make_eval(T,tanh(K))
    rho_even = max(vals[:-1][np.sum(Q[:, :-1]*Q[::-1, :-1],axis=0)>0],default=0)/alpha
    H = np.linalg.matrix_power(T/alpha,5)
    x = layer(n)
    M = x[:,None]*H*x[None,:]
    truth = float(Q[:, -1] @ (M @ Q[:, -1]))
    t = tanh(K)
    r = (1+t)/2
    L = 1 + exp(2*K*(D+2))
    c = 1-(t/(2*(r*r*cosh(2*K*D)+(1-r)**2)))**2
    count = sum((a+b)%2==0 for a,b in shapes[name])
    assert alpha**2 <= c**count * np.sum(T*T)
    rows = []
    for m in ms:
        z = root(T,route,m,kernel)
        U,u = kernel(z,m)
        assert 1-1e-10<=u<=L+1e-10
        if n<=6 or m<=4:
            reference = grid(z*T,t,m)
            assert np.max(np.abs(reference-U)) <= 3e-10
        def value(Y):
            W = Y@Y
            S = float(np.trace(W))
            B = float(np.sum(W*W))
            F = float(np.sum(M*W)/np.sum(H*W))
            err = abs(F-truth)
            cap = 2*(S*S/B-1)
            assert err <= cap+1e-10
            assert B<=u*u*S+1e-9
            return dict(corr=F,error=err,bound=cap,purity=B/(S*S))
        raw = value(U)
        even = value((U+U[::-1,:])/2)
        assert even['purity'] <= 2*L*L*c**count/r**(2*m)
        rows.append(dict(m=m,z=z,u=u,raw=raw,even=even))
    print(name,K,'spectra',vals[-2]/alpha,rho_even,'bounds',raw['bound'],even['bound'],flush=True)
    return dict(name=name,K=K,n=n,alpha=alpha,rho=float(vals[-2]/alpha),rho_even=float(rho_even),
                truth=truth,rows=rows)


def scaled_grid(T,t,m,z):
    """Evaluate the same triangular table at large z, retaining a shared scale."""
    B = T.max()
    inv = 1/(z*B)
    row = [t**j*T/B for j in range(m+1)]
    for _ in range(m):
        new = []
        for a,b in zip(row[:-1],row[1:]):
            d = (a-b)/2
            new.append((a+b)*(inv/2)+d@d)
        scale = new[0].max()
        inv = inv*inv/scale
        row = [a/scale for a in new]
    return row[0]


def elevated(name, K, m):
    T, alpha = transfer(shapes[name],K)
    t = tanh(K)
    beta = ((1-t)/2)**2
    z = 2/(beta**2*T[0,0])
    vals,Q = eigh(T)
    U = scaled_grid(T,t,m,z)
    a = np.diag(Q.T@U@Q)
    x = a/a[-1]
    d = 2**(m-1)
    assert np.max(x-(vals/alpha)**d-beta*2.**(-d)) <= 1e-10
    H = np.linalg.matrix_power(T/alpha,5)
    spin = layer(len(shapes[name]))
    M = spin[:,None]*H*spin[None,:]
    truth = float(Q[:,-1]@(M@Q[:,-1]))
    def estimate(X):
        W = X@X
        y = float(np.sum(M*W)/np.sum(H*W))
        cap = max(0.,float(2*(np.trace(W)**2/np.sum(W*W)-1)))
        assert abs(y-truth)<=cap+1e-10
        return dict(corr=y,error=abs(y-truth),bound=cap)
    raw,even = estimate(U),estimate((U+U[::-1,:])/2)
    print('elevated', name,K,m,raw['bound'],even['bound'],flush=True)
    return dict(name=name,K=K,m=m,z=float(z),raw=raw,even=even)


def exact_triangle(A,den,t,z,m):
    """Integer enclosures. The L block is nonnegative by the path expansion."""
    s = SCALE
    def div(X,n,up):
        return (X+n-1)//n if up else X//n
    def initial(j,up):
        f = (t**j)*z*s/den
        return div(A*f.numerator,f.denominator,up)
    row = [(initial(j,False),initial(j,True)) for j in range(m+1)]
    for _ in range(m):
        out = []
        for (a,A1),(b,B1) in zip(row[:-1],row[1:]):
            d = np.maximum(a-B1,0)
            D = A1-b
            assert D.min()>=0
            out.append((div(2*s*(a+b)+d@d,4*s,False),div(2*s*(A1+B1)+D@D,4*s,True)))
        row=out
    return row[0]


def rational(name,q,ms,high=False):
    T,_ = transfer(shapes[name],log(float(q)))
    route,_,_ = pinning(shapes[name],'lex','plus')
    A,den = integer_matrix(shapes[name],q.numerator,q.denominator)
    t = (q*q-1)/(q*q+1)
    _,_,kernel = make_eval(T,float(t))
    n = len(route)
    sign = np.array([1-2*(i&1) for i in range(len(T))],dtype=object)
    signs = sign[:,None]*sign[None,:]
    H = np.linalg.matrix_power(A,5)
    rows = []
    for m in ms:
        if high:
            z = 2*den / (((1-t)/2)**4 * A[0,0])
        else:
            zh = root(T,route,m,kernel)
            # A rational trial suffices for the trace certificate. No root exactness required.
            z = F(round(zh*10**17),10**17)
        lo,hi = exact_triangle(A,den,t,z,m)
        assert np.min(hi-lo)>=0 and np.min(lo)>=0
        def stats(Y,Z):
            # Common positive scale cancels.
            P,Q = Y@Y,Z@Z
            S,B = np.trace(Q), np.sum(P*P)
            cap = 2*F(S*S-B,B)
            d = [np.sum(W*H) for W in (P,Q)]
            n = [np.sum(np.where(signs>0,X,-Y)*H) for X,Y in ((P,Q),(Q,P))]
            candidates = [F(i,j) for i in n for j in d]
            return dict(cap=str(cap), upper=float(cap), interval=[str(min(candidates)-cap),
                                                                  str(max(candidates)+cap)])
        raw = stats(lo,hi)
        even = stats(lo+lo[::-1,:],hi+hi[::-1,:])
        rows.append(dict(m=m,z=str(z),raw=raw,even=even))
    bands = [[F(x) for x in row[k]['interval']] for k in ('raw','even') for row in rows]
    assert max(a for a,b in bands)<=min(b for a,b in bands)
    print('checked',name,q,'last',rows[-1]['raw']['upper'],rows[-1]['even']['upper'],flush=True)
    return dict(name=name,q=str(q),high=high,rows=rows)


if __name__=='__main__':
    certificates = [rational(name,q,[2,6,10,14])
                    for name in ('bond','square') for q in (F(5,4),F(3,2))]
    certificates += [rational('square', q, [2,3,4,5], True) for q in (F(5,4), F(3,2))]
    samples = [sample(name,K,[2,6,10,14,18])
               for name in ('2x3','3x3') for K in (0.221654626,0.45)]
    high = [elevated('3x3', 0.45, m) for m in (2,3,4,6)]
    Path(__file__).with_suffix('.json').write_text(
        json.dumps(dict(rational=certificates, floating=samples, high=high),indent=2)+'\n',encoding='utf8')

