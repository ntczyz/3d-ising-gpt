"""One fixed nonbare ladder per cell. Check the reduced rational kernel against raw spin transfer."""
from itertools import product
from math import prod
import sympy as sp
from sympy.polys.fields import field


Q = sp.Rational
v,w,lam = Q(1,2),Q(9,16),Q(35,32)
a,b,m = Q(5,7),Q(1,5),Q(3,4)
z,s,y = sp.symbols("z s y")


def single(x):
    return x/(1-x)


def mean(x):
    return (1+m)/2*single(a*x)+(1-m)/2*single(b*x)


def rational_kernel():
    F,Z,S = field("z,s",sp.QQ)
    aa,bb,mm = map(F.from_expr,(a,b,m))
    U = lambda h:(1-h*h*Z*S)/((1-h*Z)*(1-h*S))
    k,l = (U(aa)+U(bb))/2,(U(aa)-U(bb))/2
    d = lambda x:(single(aa*x)-single(bb*x))/2
    g = lambda x:(1+mm)/2*single(aa*x)+(1-mm)/2*single(bb*x)
    joint = single(Z*S)*(mm*k+l)**2 + single(aa*bb*Z*S)*(1-mm*mm)*k**2
    separate = 2*(1-mm*mm)*d(Z)*d(S)/(1-aa*bb)
    independent = Z*g(Z).diff(Z)*g(S)+g(Z)*S*g(S).diff(S)-g(Z)*g(S)
    return joint+separate-independent


def symbol():
    p = lambda h:(1-h*h)/((1-h*z)*(1-h/z))
    return sp.factor(((1+m)/2*p(a)-(1-m)/2*p(b))**2)


def coefficients(kernel):
    # Algebra in Q(z)(s). Moving/fixed poles coincide when z=a,b, so evaluate limits then.
    F = kernel.field
    Z,S = F.gens
    A = F.from_expr(symbol())
    remainder = kernel - A/(1-Z*S)
    q = {}
    for h in (a,b):
        hh = F.from_expr(h)
        h2 = (1-hh*S)**2*kernel
        c1 = (-h2.diff(S)/hh).evaluate(S,1/h)
        c2 = h2.evaluate(S,1/h)
        q[h] = (sp.factor(c1.as_expr()),sp.factor(c2.as_expr()))
        remainder -= F.from_expr(c1.as_expr())/(1-hh*S)+F.from_expr(c2.as_expr())/(1-hh*S)**2
    assert not remainder.diff(S)
    return sp.factor(A.as_expr()),q


def verify_sine_kernel(kernel):
    F = kernel.field
    Z,S = F.gens
    A = symbol()
    # Only the outside poles of A contribute nonnegative Laurent coefficients
    # in the annulus containing the unit circle. Positive half-series L.
    L = F.zero
    for h in (a,b):
        t = sp.cancel(A*(1-h*z)**2)
        L += F.from_expr(t.subs(z,1/h)/(1-h*z)**2-sp.diff(t,z).subs(z,1/h)/h/(1-h*z))
    M = F.from_expr(L.as_expr().subs(z,s))
    h0 = F.from_expr(L.as_expr().subs(z,0))
    toh = Z*S/(1-Z*S)*(L+M-h0)-Z*S/(Z-S)*((L-h0)/Z-(M-h0)/S)
    assert kernel == toh


def apply(A,q,f):
    F,Z = field("z",sp.QQ)
    ff = F.from_expr(f)
    result = F.from_expr(A)*ff
    for h,(q1,q2) in q.items():
        value = f.subs(z,h)
        slope = ff.diff(Z).as_expr().subs(z,h)
        result += F.from_expr(q1+q2)*F.from_expr(value)+F.from_expr(q2)*F.from_expr(h*slope)
    return sp.factor(result.as_expr())


def actual(count, left=v,right=v):
    """Original even-subgraph transfer. Internal rungs retained to *all* orders in w."""
    M = 1 << count
    C0 = sp.Matrix(M,M,lambda i,j:w**int(i^j).bit_count())
    n = 2*count+2
    vert = [left]+[v]*(n-2)+[right]
    bridges = [3<<(2*i) for i in range(count+1)]
    rungs = [3<<(2*i+1) for i in range(count)]
    def syndrome(mask,edges):
        out = 0
        for i,e in enumerate(edges):
            if mask & (1<<i):
                out ^= e
        return out
    def block(parity):
        extra = syndrome(parity,bridges)
        diag = [prod(k for j,k in enumerate(vert) if (extra^syndrome(i,rungs)) & (1<<j))
                for i in range(M)]
        return sp.diag(*diag)*C0
    T = block(0)
    base = lam**count
    rr = (base*sp.eye(M)-T).nullspace()[0]
    ll = (base*sp.eye(M)-T.T).nullspace()[0].T
    ll = ll/(ll*rr)[0]
    st,inv = {},{}
    for par in range(1 << (count+1)):
        st[par] = block(par)
        inv[par] = (base*sp.eye(M)-st[par]+(rr*ll if par==0 else sp.zeros(M))).inv()
    zero = (0,)*(count+1)
    pval,vec,lg = {zero:base},{zero:rr},{}
    toggles = list(product((0,1),repeat=count+1))[1:]
    for p in list(product(range(3),repeat=count+1))[1:]:
        ok = lambda s: all(x<=y for x,y in zip(s,p))
        sub = lambda s: tuple(x-y for x,y in zip(p,s))
        par = sum((i%2)<<j for j,i in enumerate(p))
        old = [q for q in pval if q!=zero and ok(q)]
        h = st[par]*sum((vec[sub(q)] for q in toggles if ok(q)),sp.zeros(M,1))
        h -= sum((pval[q]*vec[sub(q)] for q in old),sp.zeros(M,1))
        if par==0:
            pval[p] = (ll*h)[0]
            h -= pval[p]*rr
            lg[p] = (pval[p]-sum((pval[q]*(sum(p)-sum(q))*lg[sub(q)] for q in old),sp.S.Zero)/sum(p))/base
        vec[p] = inv[par]*h
    return lg[(2,)*(count+1)]


def root_sum(A,q,small):
    """Solve the four regularity conditions for a rational right cap at a fixed fugacity."""
    import mpmath as mp
    mp.mp.dps = 80
    small = mp.mpf(small)
    def conv(x): return mp.mpf(int(x.p))/int(x.q)
    aa,bb,pm,rr = map(conv,(a,b,(1+m)/2,v))
    roots = []
    x = sp.Symbol("x")
    L = lambda a:1+a*a-a*x
    for sign in (1,-1):
        # Two roots of D_a D_b ± sqrt(y) N. Keep one interior z from each reciprocal pair.
        base = sp.Poly(L(a)*L(b),x)
        solo = sp.Poly((1+m)/2*(1-a*a)*L(b)-(1-m)/2*(1-b*b)*L(a),x)
        coeff = [conv(base.nth(k))-sign*mp.sqrt(small)*conv(solo.nth(k)) for k in (2,1,0)]
        for X in mp.polyroots(coeff):
            roots.append(2/(X+mp.sqrt(X*X-4)))
    functions = [sp.lambdify(z,entry,"mpmath")
                 for h,(c,d) in q.items() for entry in (c+d,h*d)]
    seed = lambda x:rr*x/(1-rr*x)
    rows = mp.matrix([[g(x) for g in functions] for x in roots])
    jets = mp.lu_solve(rows,mp.matrix([-seed(x)/small for x in roots]))
    result = (seed(rr)+small*sum(g(rr)*c for g,c in zip(functions,jets)))/(
        1-small*sp.lambdify(z,A,"mpmath")(rr))
    return result


if __name__=="__main__":
    H = rational_kernel()
    verify_sine_kernel(H)
    A,q = coefficients(H)
    print("Denominator:",sp.factor(H.denom.as_expr()),flush=True)
    f = z*v/(1-z*v)
    terms = []
    for k in range(3):
        val = f.subs(z,v)
        terms.append(val)
        expected = actual(k)
        assert val == expected, (k,val,expected)
        print(k,val,flush=True)
        if k<2:
            f = apply(A,q,f)
    for _ in range(3):
        f = apply(A,q,f)
        terms.append(f.subs(z,v))
    import mpmath as mp
    at = root_sum(A,q,"0.0001")
    def sine(theta):
        x = mp.cos(theta)
        pv = lambda f:(1-f*f)/(1+f*f-2*f*x)
        cap = mp.mpf("0.5")*mp.sin(theta)/(mp.mpf("1.25")-x)
        return cap*cap/(1-mp.mpf("0.0001")*(mp.mpf(9)/16*pv(mp.mpf(5)/7)*pv(mp.mpf(1)/5))**2)
    integral = (2/mp.pi)*mp.quad(sine,[0,mp.pi])
    assert abs(at-integral)<mp.mpf("1e-65")
    partial = sum(mp.mpf(int(h.p))/int(h.q)*mp.mpf("0.0001")**i for i,h in enumerate(terms))
    assert abs(at-partial)<mp.mpf("1e-17")
    print("Four-root sum:",mp.nstr(at,22),"six-term discrepancy:",mp.nstr(abs(at-partial),5),
          "sine integral discrepancy:",mp.nstr(abs(at-integral),5))
