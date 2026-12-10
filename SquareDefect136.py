"""Compare the two-mode formula to the underlying spin-polynomial logarithm."""
from fractions import Fraction as Q

from SideDefect136 import compare


def check(t, depth):
    # compare returns coefficients from direct spin transfer and logarithm.
    physical = compare(2, 2, t, depth)
    a, b = (t+t**3)/(1+t**4), 2*t*t/(1+t**4)
    trace, det = 2*(1-b)*(1+2*b), (1-b)**2
    tr_n = [Q(2), trace]
    for _ in range(depth+1):
        tr_n.append(trace*tr_n[-1]-det*tr_n[-2])
    assert 2*a*a == b*(1+b)
    for n in range(depth+1):
        total = Q(0)
        for k in range(n+1):
            l = n-k
            exact = Q(physical[f"{k},{l}"])
            multiplicity = (2 if k else 1)*(2 if l else 1)
            predicted = -multiplicity*tr_n[n+2]*b*b/(2*(1-b)**2)
            assert exact == predicted, (t, k, l, exact, predicted)
            total += exact
        if n:
            assert total == -2*n*tr_n[n+2]*b*b/(1-b)**2
    print(f"t={t}, {len(physical)} physical positions passed (k+l<={depth}), "
          f"F11={physical['1,1']}")


if __name__ == "__main__":
    check(Q(1, 5), 5)
    check(Q(1, 3), 5)
    check(Q(-1, 2), 5)
