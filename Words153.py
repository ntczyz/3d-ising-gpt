"""Uniform auxiliary filter, exact trace certificates, and power controls.
One CPU. Uses the same normalization and plus anchor as Fold150Return.
"""
from math import sqrt, isqrt
from Fold150Return import (
    shapes, transfer, pinning, integer_matrix, alpha_interval,
    F, np, eigh, brentq, log, exp, Path, json
)


def inverse(x, n):
    for _ in range(n):
        x = sqrt(1 + 4*x) - 1
    return x


def measure(T, route, m):
    """Find a trial scalar root. The floating iteration does not use alpha."""
    def build(z, cut):
        U = z * T
        for k in range(m):
            U = 0.5*U + 0.25*(U@U)
            if cut and U[0, 0] >= 2:
                return 1.
        if cut:
            for y, n in route:
                C = U[np.ix_(y, n)]
                U = U[np.ix_(y, y)] + C@C.T
                if U[0, 0] >= 2:
                    return 1.
            return float(U[0, 0]) - 1.
        return (U+U.T)/2
    hi = 1/float(T.sum(axis=1).max())
    while build(hi, True) < 0:
        hi *= 1.35
    z = float(brentq(lambda z: build(z, True), 0., hi, xtol=1e-24, rtol=1e-15))
    return z, build(z, False)


def layer(n):
    return 1.-2*(np.arange(1 << n) & 1)


def floating(name, K, mlist, separation):
    T, alpha = transfer(shapes[name], K)
    route, _, _ = pinning(shapes[name], 'lex', 'plus')
    lam, Q = eigh(T)
    h = Q[:, -1]
    D = layer(len(route))
    T0 = T/alpha
    H = np.linalg.matrix_power(T0, separation)
    mark = D[:, None]*H*D[None, :]
    expected = float(h @ (mark @ h))

    def corr(V):
        return float(np.sum(mark * V) / np.sum(H * V))

    def standard_power(n):
        A = T.copy()
        for _ in range(n):
            A = A@A
            A /= np.trace(A)
        return abs(corr(A) - expected)

    rows = []
    measured = {m: measure(T, route, m) for m in sorted(set(mlist)|{m+1 for m in mlist})}
    for m in mlist:
        z, U = measured[m]
        w = measured[m+1][0]
        V = U@U
        S, B = float(np.trace(V)), float(np.sum(V*V))
        cap = 2*(S*S/B - 1)
        alo = inverse(max(1., sqrt(B/S)), m)/z
        ahi = inverse(B**0.25, m)/z
        pair = (4*z-2*w)/w**2
        err = abs(corr(V)-expected)
        assert alo <= alpha*(1+2e-11) and ahi >= alpha*(1-2e-11)
        assert err <= cap + 2e-11
        rows.append(dict(m=m, z=z, root_error=abs(inverse(1., m)/z/alpha-1.),
                         pair_error=abs(pair/alpha-1.), alpha_lo=alo, alpha_hi=ahi,
                         relative_width=(ahi-alo)/alpha, correlation=corr(V),
                         correlation_error=err, certificate=cap,
                         linear_power_error=abs(corr(np.linalg.matrix_power(T0, m+1))-expected),
                         binary_power_error=standard_power(m+1)))
    print(name, K, 'rho', lam[-2]/alpha, 'last', rows[-1]['correlation_error'],
          rows[-1]['certificate'], flush=True)
    return dict(name=name, K=K, separation=separation, alpha=alpha,
                rho=float(lam[-2]/alpha), truth=expected, rows=rows)


SCALE = 1 << 188


def rational(A, den, z, m, up, route=None):
    def divide(x, d):
        return (x + d-1)//d if up else x//d
    s = SCALE
    U = divide(A * (s*z.numerator), den*z.denominator)
    for _ in range(m):
        U = divide((2*s)*U + U@U, 4*s)
    if route is None:
        return divide(U@U, s)
    for y, n in route:
        C = U[np.ix_(y, n)]
        U = U[np.ix_(y, y)] + divide(C@C.T, s)
    return U[0, 0]


def ceil_sqrt(x):
    return 1+isqrt(x-1)


def exact_root(A, den, z, route, m):
    scale = 10**18
    num = round(z*scale)
    for radius in (10**4, 10**5, 10**6):
        lo, hi = F(num-radius, scale), F(num+radius, scale)
        if (lo > 0 and rational(A, den, lo, m, True, route) < SCALE
                and rational(A, den, hi, m, False, route) > SCALE):
            return lo, hi
    raise ArithmeticError('failed to enclose the full root')


def exact(name, q, mlist, separations):
    T, _ = transfer(shapes[name], log(float(q)))
    route, _, _ = pinning(shapes[name], 'lex', 'plus')
    A, den = integer_matrix(shapes[name], q.numerator, q.denominator)
    al, ah = alpha_interval(A, den)
    s = SCALE
    spin = np.array([1-2*(i&1) for i in range(len(T))], dtype=object)
    sign = spin[:, None]*spin[None, :]
    rows = []
    roots = {m:exact_root(A, den, measure(T, route, m)[0], route, m)
             for m in sorted(set(mlist)|{m+1 for m in mlist})}
    for m in mlist:
        lo, hi = roots[m]
        wlo, whi = roots[m+1]
        # Intervals for V evaluated at exactly the same rational z = hi.
        Vl, Vh = (rational(A, den, hi, m, up) for up in (False, True))
        Sh = np.trace(Vh)
        Fl, Fh = np.sum(Vl*Vl), np.sum(Vh*Vh)
        # V is scaled by s. Enclose g^[m](z*alpha), then invert m times.
        lower = max(s, isqrt((Fl*s)//Sh))
        upper = ceil_sqrt(ceil_sqrt(Fh*s*s))
        assert 0 < lower <= upper
        for _ in range(m):
            lower = isqrt(s*s + 4*s*lower) - s
            upper = ceil_sqrt(s*s + 4*s*upper) - s
        a, b = F(lower, s)/hi, F(upper, s)/hi
        assert a <= ah and al <= b and a <= b
        # Certified scalar pair errors against independent Collatz estimates.
        assert 4*lo-2*whi > 0
        ep = max(abs((4*lo-2*whi)/whi**2/ah-1), abs((4*hi-2*wlo)/wlo**2/al-1))
        cap = 2*F(Sh**2-Fl, Fl)
        intervals = []
        for n in separations:
            H = np.linalg.matrix_power(A, n)
            dl, dh = np.sum(H*Vl), np.sum(H*Vh)
            nl = np.sum(H*np.where(sign > 0, Vl, -Vh))
            nh = np.sum(H*np.where(sign > 0, Vh, -Vl))
            candidates = [F(i,j) for i in (nl, nh) for j in (dl, dh)]
            left, right = min(candidates)-cap, max(candidates)+cap
            assert left <= right and left <= 1 and right >= -1
            intervals.append(dict(n=n, bounds=[str(left), str(right)], width=float(right-left)))
        rows.append(dict(m=m, z=[str(lo),str(hi)], next_z=[str(wlo),str(whi)],
                         alpha=[str(a),str(b)], scalar_pair_relative_error_max=str(ep),
                         relative_width=float((b-a)/a), certificate=str(cap),
                         correlations=intervals))
    for n in range(len(separations)):
        bounds = [[F(x) for x in row['correlations'][n]['bounds']] for row in rows]
        assert max(a for a,b in bounds) <= min(b for a,b in bounds)
    print('exact', name, q, 'last', rows[-1]['relative_width'],
          float(F(rows[-1]['certificate'])), flush=True)
    return dict(name=name, q=str(q), collatz=[str(al),str(ah)], rows=rows)


if __name__ == '__main__':
    rigor = [exact(name, q, [0, 2, 4, 8, 12, 16], [0, 1, 5, 25])
             for name in ('one', 'bond', 'square')
             for q in (F(5,4), F(3,2))]
    samples = [floating('2x3', K, [0, 2, 4, 8, 12, 16], 5)
               for K in (0.12, 0.221654626, 0.45)]
    samples += [floating('3x3', K, [2, 6, 10, 14], 5)
                for K in (0.221654626, 0.45)]
    Path(__file__).with_suffix('.json').write_text(
        json.dumps(dict(rational=rigor, floating=samples), indent=2)+'\n', encoding='utf8')

