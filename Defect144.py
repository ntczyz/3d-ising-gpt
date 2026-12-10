"""Two-state rung ladder and an independent original-spin port recurrence over exact rationals."""
from itertools import product, combinations
from fractions import Fraction as F
from math import prod
import sympy as sp


N = 5  # Taylor coefficients through w^4


def const(a):
    return [a] + [0*a]*(N-1)


def plus(*args):
    return [sum(items[1:],items[0]) for items in zip(*args)]


def scale(c,a):
    return [c*x for x in a]


def conv(a,b,op=lambda x,y:x*y):
    return [sum((op(a[j],b[k-j]) for j in range(1,k+1)),op(a[0],b[k]))
            for k in range(N)]


def inverse(a):
    inv0 = a[0].inv() if isinstance(a[0],sp.MatrixBase) else 1/a[0]
    b = [inv0]
    for k in range(1,N):
        b.append(-inv0*sum((a[j]*b[k-j] for j in range(1,k)),a[k]*b[0]))
    return b


def geometric(z,a):
    # Positive durations only: F(X)=(I-X)^(-1)-I.
    unit = const(sp.eye(a[0].rows))
    return plus(inverse(plus(unit,scale(-z,a))),scale(-1,unit))


def defect(v,r,s,derivative=False):
    v,r,s = map(sp.Rational,(v,r,s))
    u = v*v
    one = const(sp.Integer(1))
    lam = [1,0,u/(1-u),0,-u**2/(1-u)**3]
    ilam = inverse([sp.Rational(x) for x in lam])
    sign = (1,-1)
    def raw(fn):
        b0 = sp.Matrix([[fn(x*y)/2 for y in sign] for x in sign])
        return conv(ilam,[b0,b0*sp.diag(*sign),sp.zeros(2),sp.zeros(2),sp.zeros(2)])
    P = raw(lambda q:1+u*q)
    A = raw(lambda q:v*(1+q))
    C = raw(lambda q:q*(1+u*q))
    gamma = plus(scale(1+u,ilam),scale(-1,one))
    invgap = inverse(plus(one,scale(-1,gamma)))
    ident = const(sp.eye(2))
    proj = conv(invgap,plus(P,scale(-1,conv(gamma,ident))))
    gap = conv(invgap,plus(ident,scale(-1,proj)))
    kron = lambda x,y:conv(x,y,sp.kronecker_product)
    def pair_plus(*args):
        return tuple(plus(*xs) for xs in zip(*args))
    def fixed(X):
        return X,scale(0,X)
    def linear(x,dx,X):
        f = geometric(x,X)
        inv = plus(f,const(sp.eye(X[0].rows)))
        return f,scale(dx,conv(conv(inv,X),inv)) if dx and derivative else scale(0,f)
    def pair_mul(X,Y):
        return conv(X[0],Y[0]),plus(conv(X[1],Y[0]),conv(X[0],Y[1]))
    def sandwich(X,Y,Z):
        return pair_mul(pair_mul(X,Y),Z)
    left,right = linear(r,1,A),linear(s,0,A)
    def overlap(X,Y,Z):
        outside = pair_plus(fixed(const(sp.eye(X[0].rows))),linear(r,1,X),linear(s,0,Y))
        return sandwich(outside,linear(r*s,s,Z),outside)
    joint = pair_plus(overlap(A,A,C),sandwich(left,fixed(gap),right),sandwich(right,fixed(gap),left))
    independent = overlap(kron(A,P),kron(P,A),kron(A,A))
    i = int(derivative)
    inside = conv(proj,joint[i])[4].trace()-conv(kron(proj,proj),independent[i])[4].trace()
    end = conv(proj,left[i])[4].trace()
    isolated = lam[4]-lam[2]**2/2
    return tuple(map(F,(inside,end,isolated)))


def true_jet(vertical,mults):
    """Original column parity transfer with every vertex longitudinal coupling independent."""
    zero = (0,)*len(mults)
    steps = list(product((0,1),repeat=len(mults)))[1:]
    eig,vec,logs = {zero:F(1)},{zero:F(1)},{}
    for p in product(*(range(d+1) for d in mults)):
        if p == zero:
            continue
        def below(s):
            return all(a<=b for a,b in zip(s,p))
        def sub(s):
            return tuple(a-b for a,b in zip(p,s))
        rhs = sum(vec[sub(s)] for s in steps if below(s))
        parity = sum((k%2)<<i for i,k in enumerate(p))
        sources = parity ^ (parity << 1)
        w = prod(k for i,k in enumerate(vertical) if sources & (1<<i))
        old = [s for s in eig if s != zero and below(s)]
        if sources:
            vec[p] = (w*rhs-sum(eig[s]*vec[sub(s)] for s in old))/(1-w)
        else:
            vec[p] = 0
            eig[p] = rhs
            logs[p] = rhs-sum((eig[s]*(sum(p)-sum(s))*logs[sub(s)] for s in old),F(0))/sum(p)
    return logs[mults]


def bond_poly(signs):
    a = [1]+[0]*(N-1)
    for s in signs:
        for k in range(N-1,0,-1):
            a[k] += s*a[k-1]
    return a


def finite(height,v,r,s):
    """Finite free height: physical 4-column enumeration versus a 2-state rung path."""
    # Intervals are bond-time masks [j,k).
    masks = [(1 << k)-(1 << j) for j,k in combinations(range(height),2)]
    z,xy,x,y = [[F(0)]*N for _ in range(4)]
    h = 2*v/(1+v*v)
    for spins in product((-1,1),repeat=height):
        changes = sum((a!=b)<<j for j,(a,b) in enumerate(zip(spins,spins[1:])))
        weight = F(1,2**height)*prod(1+v*v*a*b for a,b in zip(spins,spins[1:]))
        w = scale(weight,bond_poly(spins))
        def cond(i,j):
            if (i^j)&changes:
                return 0
            return (-1)**((i&j&changes).bit_count())*h**((i^j).bit_count())
        z = plus(z,w)
        x = plus(x,scale(sum(r**i.bit_count()*cond(i,0) for i in masks),w))
        y = plus(y,scale(sum(s**i.bit_count()*cond(0,i) for i in masks),w))
        xy = plus(xy,scale(sum(r**i.bit_count()*s**j.bit_count()*cond(i,j)
                                for i in masks for j in masks),w))
    iz = inverse(z)
    two_state = plus(conv(xy,iz),scale(-1,conv(conv(x,iz),conv(y,iz))))[4]
    # Independent physical spin signs and multivariate formal logarithm.
    vs = (r,v,v,s)
    indices = list(product(range(2),range(3),range(2)))
    raw = dict.fromkeys(indices,0)
    den = (1 << (4*height))*prod(k.denominator**(height-1) for k in vs)
    for all_spins in range(1 << (4*height)):
        columns = [(all_spins>>(j*height))&((1<<height)-1) for j in range(4)]
        num = 1
        rows = []
        for j,(col,k) in enumerate(zip(columns,vs)):
            changes = ((col^(col>>1))&((1<<(height-1))-1)).bit_count()
            num *= (k.denominator-k.numerator)**changes*(k.denominator+k.numerator)**(height-1-changes)
            if j:
                diff = columns[j-1]^col
                a = bond_poly(1-2*((diff>>i)&1) for i in range(height))
                rows.append(a)
        for idx in indices:
            raw[idx] += num*prod(a[2*i] for a,i in zip(rows,idx))
    raw = {i:F(x,den) for i,x in raw.items()}
    logs = {}
    zero = (0,0,0)
    assert raw[zero] == 1
    for i in indices[1:]:
        logs[i] = raw[i]-sum((raw[j]*(sum(i)-sum(j))*logs[tuple(a-b for a,b in zip(i,j))]
                              for j in indices if j not in (zero,i)
                              and all(b<=a for a,b in zip(i,j))),F(0))/sum(i)
    assert logs[(1,2,1)] == two_state
    return two_state


if __name__ == "__main__":
    for v,r,s in [(F(1,5),F(2,7),F(3,8)),(F(2,7),F(2,7),F(2,7)),
                  (F(-1,4),F(1,7),F(-3,10)),(F(1,6),F(-1,5),F(-2,9))]:
        ans = defect(v,r,s)
        expected = (true_jet((r,v,v,s),(2,4,2)),
                    true_jet((r,v,v),(2,4)),true_jet((v,v),(4,)))
        assert ans == expected, (v,r,s,ans,expected)
        print(v,r,s,ans)
        if r != v:
            center = defect(v,v,s)[0]
            slope = defect(v,v,s,derivative=True)[0]
            lam = 1+v*v-v*(r+1/r)
            longer = (1-v*v)**2*(ans[0]-center)/lam**2 - v*(1-v*v)*slope/lam
            assert longer == true_jet((r,v,v,v,s),(2,2,4,2))
            print("One added left bridge",longer)
    for height in (2,3,4):
        print("Finite free height",height,finite(height,F(1,5),F(2,7),F(3,8)))
