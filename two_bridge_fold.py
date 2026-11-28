"""Boundary-parity folding for the open 4 x 3 x 2 slab (two interior vertical bonds)."""
import numpy as np
import sympy as sp


def sectors():
    edges = [(i, j) for i in range(12) for j in (i+3, i+1)
             if j < 12 and (j == i+3 or j//3 == i//3)]
    sheet = np.zeros((4096, 18), dtype=np.int64)
    sheet[0, 0] = 1
    masks = np.arange(4096)
    for i, j in edges:
        sheet[:, 1:] += sheet[masks ^ (1<<i) ^ (1<<j), :-1]
    polynomials = np.zeros((4, 45), dtype=np.int64)
    for s in range(4096):
        b = ((s>>4)&1) + 2*((s>>7)&1)
        k = s.bit_count()-b.bit_count()
        polynomials[b,k:k+35] += np.convolve(sheet[s],sheet[s])
    return polynomials


if __name__ == '__main__':
    t=sp.symbols('t')
    p=[sp.Poly.from_list(list(map(int, reversed(row))), t) for row in sectors()]
    assert p[1] == p[2]
    det=p[0]*p[3]-p[1]*p[2]
    print('determinant factors:',sp.factor(det.as_expr()))
    q=sp.Rational(5,23)
    a,b,c,d=[f.eval(q) for f in p]
    ratio=(a+q*b+q*c+q*q*d)*a/((a+q*b)*(a+q*c))
    print('mixed log pressure per site:',(sp.log(ratio)/24).evalf(12))
