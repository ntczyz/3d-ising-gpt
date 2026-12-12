"""Actual prefix Perron roots and independent dyadic certificates. One CPU."""
from Fold150Return import (
    shapes,
    transfer,
    pinning,
    integer_matrix,
    F,
    np,
    eigh,
    brentq,
    log,
    exp,
    Path,
    json,
)


def section(T, z, route, R):
    U = z * T
    with np.errstate(over="ignore", invalid="ignore"):
        for Y, N in route:
            C = U[np.ix_(Y, N)]
            X = U[np.ix_(N, N)]
            V = C.T
            for _ in range(R - 2):
                V = C.T + X @ V
            U = U[np.ix_(Y, Y)] + C @ V
            U = (U + U.T) / 2
            if not np.all(np.isfinite(U)) or U.max() > 5:
                return None
    return U


def top(U):
    return (
        10.0
        if U is None
        else float(eigh(U, eigvals_only=True, subset_by_index=(len(U) - 1, len(U) - 1))[0])
    )


def rational_section(A, den, z, route, R, up, bits=190):
    scale = 1 << bits
    div = lambda X, Y: (X + (Y - 1 if up else 0)) // Y
    B = div(A * (scale * z.numerator), den * z.denominator)
    for Y, N in route:
        C = B[np.ix_(Y, N)]
        X = B[np.ix_(N, N)]
        V = C.T
        for _ in range(R - 2):
            V = C.T + div(X @ V, scale)
        B = B[np.ix_(Y, Y)] + div(C @ V, scale)
    return B, scale


def cert(A, den, z, route, R, up, rate=F(1)):
    # A floating vector is only a proposal. All inequalities use exact integers.
    B, s = rational_section(A, den, z, route, R, up)
    vec = eigh(np.array(B / s, dtype=float), subset_by_index=(len(B) - 1, len(B) - 1))[1][:, 0]
    v = np.array([max(1, round(abs(u) * 10**24)) for u in vec], dtype=object)
    for k in range(5):
        w = B @ v
        gap = w * rate.denominator - v * (s * rate.numerator)
        if (up and max(gap) < 0) or (not up and min(gap) > 0):
            return True
        v = w
    return False


def log_bracket(x, n=18):
    # Bound log x by 2*atanh(r) and a rational geometric remainder, after powers of two.
    assert x >= 1

    def near(y):
        r = F(y - 1, y + 1)
        lo = sum(2 * r ** (2 * k + 1) / (2 * k + 1) for k in range(n))
        return lo, lo + 2 * r ** (2 * n + 1) / ((2 * n + 1) * (1 - r * r))

    d = 0
    while x > 2:
        x /= 2
        d += 1
    a, b = near(x)
    c, e = near(F(2))
    return a + d * c, b + d * e


def checked(A, den, T, route, zs, q, D, R):
    p = 1 / (1 + q ** (2 * (D + 2)))
    a = 1 + 1 / (2 * q ** (2 * (D + 2)))
    L = 1 / (1 - (1 - p) ** (R - 1))
    C = log_bracket(2 * a * L)
    theta = 1 - log_bracket(a)[1] / C[0]
    brackets = []
    scale = 10**17
    for j, z in enumerate(zs):
        m = round(z * scale)
        for radius in (350, 1000, 10**4, 10**5, 10**6, 10**7):
            lo, hi = F(m - radius, scale), F(m + radius, scale)
            if (
                lo > 0
                and cert(A, den, lo, route[:j], R, True)
                and cert(A, den, hi, route[:j], R, False)
            ):
                break
        else:
            raise ValueError(("root failure", j, z))
        brackets.append((lo, hi))
    # Use a rational lower Taylor bound for exp to test the stronger uniform gap.
    for j, (lo, hi) in enumerate(brackets):
        if j:
            assert (lo / brackets[j - 1][1]) ** (R**j) * (1 - p**R) > 1
        # Round exponent down to suppress denominator growth without losing the inequality.
        e = F((C[0] * theta**j * scale) // 1, scale)
        ex = F(1)
        for k in range(30, 0, -1):
            ex = 1 + e * ex / k
        y = brackets[-1][1] / ex
        assert y < lo and cert(A, den, y, route[:j], R, True, 1 / a), (j, zs)
        if j < len(route):
            assert cert(A, den, hi, route[: j + 1], R, True, 1 - p**R)
            prev = log_bracket(brackets[-1][0] / hi)[0]
            nxt = log_bracket(brackets[-1][1] / brackets[j + 1][0])[1]
            Llo = log_bracket(L)[0]
            tau = Llo / (Llo + log_bracket(1 / (1 - p**R))[1])
            assert nxt <= tau * prev
    return [[str(lo), str(hi)] for lo, hi in brackets]


def run(name, q, order, R, rigor=False):
    K = log(float(q))
    P = shapes[name]
    T, alpha = transfer(P, K)
    route, D, _ = pinning(P, order, "plus")
    p = 1 / (1 + exp(2 * K * (D + 2)))
    L = 1 / (1 - (1 - p) ** (R - 1))
    a = 1 + 0.5 * exp(-2 * K * (D + 2))
    C = log(2 * a * L)
    theta = 1 - log(a) / C
    tau = log(L) / (log(L) - np.log1p(-(p**R)))
    zs = [1 / alpha]
    for j in range(1, len(route) + 1):

        def eq(z):
            return top(section(T, z, route[:j], R)) - 1

        lo = zs[-1]
        hi = 1.025 * lo
        while eq(hi) < 0:
            hi *= 1.1
        if eq(lo) > 0:
            lo *= 1 - 1e-10
        zs.append(float(brentq(eq, lo, hi, xtol=1e-24, rtol=1e-15)))
    ratios = [log(zs[-1] / z) for z in zs]
    lower = []
    gaps = []
    res = []
    for j, z in enumerate(zs):
        e = C * theta**j
        gaps.append(top(section(T, zs[-1] * exp(-e), route[:j], R)))
        assert gaps[-1] < 1 / a + 1e-10 and ratios[j] < e
        if j:
            step = log(z / zs[j - 1])
            assert step >= -np.log1p(-(p**R)) / R**j - 1e-10
            assert ratios[j] <= ratios[j - 1] * tau + 1e-10
            lower.append(float(step))
            res.append(float(ratios[j] / ratios[j - 1]) if ratios[j - 1] > 1e-12 else None)
    out = dict(
        name=name,
        q=str(q),
        K=K,
        order=order,
        R=R,
        D=D,
        a=a,
        L=L,
        C=C,
        theta=theta,
        tau=float(tau),
        z=zs,
        log_remaining=ratios,
        log_steps=lower,
        fraction_remaining=res,
        scaled_radius=gaps,
    )
    if rigor:
        A, den = integer_matrix(P, q.numerator, q.denominator)
        out["brackets"] = checked(A, den, T, route, zs, q, D, R)
    print(
        name,
        q,
        order,
        R,
        "end",
        zs[-1],
        "maxratio",
        max((u or 0 for u in res), default=0),
        flush=True,
    )
    return out


if __name__ == "__main__":
    tests = [
        run(name, q, "lex", R, True)
        for name in ("one", "bond", "square", "2x3")
        for q in (F(5, 4), F(3, 2))
        for R in (2, 3)
    ]
    for K in (0.0, 0.12, 0.221654626, 0.45):
        for R in (2, 3):
            for order in ("lex", "center"):
                tests.append(run("3x3", exp(K), order, R))
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(tests, indent=2) + "\n", encoding="utf8"
    )
