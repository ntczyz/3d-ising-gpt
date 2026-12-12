"""Implicit equation for the two leading consecutive third multiplicative differences."""
from pathlib import Path
from functools import reduce
from math import gcd
from hashlib import sha256
import json
import sympy as s

X, U, V = s.symbols("X U V")
q = s.Rational(-1, 2)
P = (140 + 14 * X - X**2) * (28 - 2 * X + X**2)
normals = [(-1, 0), (3, -1), (-3, 3), (1, -3), (0, 1)]


def pj(j):
    return s.Poly(s.expand(2 ** (4 * j) * P.subs(X, q**j * X)), X, domain=s.ZZ)


def right_pair(j):
    return pj(j + 3) * pj(j + 1) ** 3, pj(j + 2) ** 3 * pj(j)


def basic():
    f = [pj(j) for j in range(5)]
    assert all(f[i].gcd(f[j]).degree() == 0 for i in range(5) for j in range(i))
    n, d = right_pair(0)
    m, e = right_pair(1)
    a = n * d.eval(1) - d * n.eval(1)
    b = m * e.eval(1) - e * m.eval(1)
    assert all(t.degree() == 16 for t in [n, d, m, e, a, b])
    assert n.gcd(d).degree() == m.gcd(e).degree() == 0
    assert a.gcd(b).monic().as_expr() == X - 1
    assert n.eval(0) == d.eval(0) != 0
    assert n.LC() == d.LC() and m.LC() == e.LC()
    assert (n.diff().eval(0) - d.diff().eval(0)) / d.eval(0) == -s.Rational(27, 280)
    return n, d, m, e


def monomial(row):
    assert len(row) == 17
    # Interpolation on x=2,...,18; no leading-coefficient drops at 1.
    out = [s.S.Zero] * 17
    b = [s.S.One]
    for k in range(17):
        for i, v in enumerate(b):
            out[i] += v * row[0]
        row = [v - u for u, v in zip(row, row[1:])]
        b = [(a - (2 + k) * c) / (k + 1) for a, c in zip([s.S.Zero] + b, b + [s.S.Zero])]
    assert all(x.is_integer for x in out)
    return out


def resultant():
    n, d, m, e = basic()
    table = [
        [int((n - u * d).resultant(m - v * e)) for v in range(2, 19)] for u in range(2, 19)
    ]
    col = [monomial(r) for r in table]
    rows = [monomial(list(r)) for r in zip(*col)]
    coeff = {(i, j): int(c) for j, r in enumerate(rows) for i, c in enumerate(r) if c != 0}
    content = reduce(gcd, coeff.values())
    coeff = {k: v // content for k, v in sorted(coeff.items())}
    for u, v in [(23, 25), (-10, 0), (20, -21)]:
        assert sum(c * u**i * v**j for (i, j), c in coeff.items()) * content == (
            n - u * d
        ).resultant(m - v * e)
    assert max(i for i, j in coeff) == max(j for i, j in coeff) == 16
    # Direct homogeneous substitution at polynomial level, with no divisions.
    first = [n**i * d ** (16 - i) for i in range(17)]
    second = [m**j * e ** (16 - j) for j in range(17)]
    assert sum(c * first[i] * second[j] for (i, j), c in coeff.items()).is_zero
    return coeff


def report():
    c = resultant()
    minima = [min(a * i + b * j for i, j in c) for a, b in normals]
    maxima = [max(a * i + b * j for i, j in c) for a, b in normals]
    widths = [y - x for x, y in zip(minima, maxima)]
    assert widths == [16, 36, 36, 36, 16] and -sum(minima) == 60
    assert len(c) == 135
    rows = []
    for (i, j), coef in c.items():
        exponents = [a * i + b * j - r for (a, b), r in zip(normals, minima)]
        assert min(exponents) >= 0 and sum(exponents) == 60
        rows.append(
            dict(i=i, j=j, coefficient=str(coef), W_powers=exponents, t_power=4 * (i + j))
        )
    assert min(t["t_power"] for t in rows) == 0 and max(t["t_power"] for t in rows) == 128
    # Reinsert the trajectory leading data, independently of R's construction.
    direct = json.loads(Path(__file__).with_name("Tropical149.json").read_text())
    for m in range(4, 7):
        w = [direct[str(j)] for j in range(m, m + 5)]
        total = 0
        pole = set()
        for term in rows:
            val = int(term["coefficient"])
            exponent = -term["t_power"]
            for item, power in zip(w, term["W_powers"]):
                val *= item["leading"] ** power
                exponent += item["degree"] * power
            total += val
            pole.add(exponent)
        assert total == 0 and len(pole) == 1
    print(len(c), minima, maxima, widths, flush=True)
    return dict(minimum=minima, maximum=maxima, width=widths, degree=-sum(minima), terms=rows)


if __name__ == "__main__":
    data = report()
    p = Path(__file__).with_suffix(".json")
    p.write_text(json.dumps(data, indent=2) + "\n", encoding="utf8")
    print(p.stat().st_size, sha256(p.read_bytes()).hexdigest())
