"""Periodic and adjacent-letter bounds from a positive three-wing transfer."""
from fractions import Fraction
from math import log1p
from unittest.mock import patch

import numpy as np
import PartitionDesign13 as geometry
from WingPack16 import OFF


def witness(matrix):
    ones = np.ones(matrix.shape[0], dtype=object)
    return matrix @ (matrix @ (matrix @ ones))


def compare(matrix, source, target):
    ratios = [Fraction(x, y) for x, y in zip(matrix @ source, target)]
    return min(ratios), max(ratios)


def main():
    with patch.object(geometry, "OFF", OFF):
        a, _ = geometry.matrix(geometry.A, Fraction(9, 41))
        b, _ = geometry.matrix(geometry.B, Fraction(9, 41))
    def bracket(matrix):
        v = witness(matrix)
        return compare(matrix, v, v)
    def relative(x, y):
        return x[0] / y[1] - 1, x[1] / y[0] - 1
    al, ah = bracket(a)
    bl, bh = bracket(b)
    lo, hi = relative(bracket(a @ b), (al * bl, ah * bh))
    assert Fraction(774094, 10**15) < lo <= hi < Fraction(774096, 10**15)
    print("mixed excess", float(lo), float(hi), "per site", log1p(float(lo)) / 216)
    lo, hi = relative(bracket(a @ a @ b @ b), bracket(a @ b @ a @ b))
    assert hi < 0
    print("same counts, different order", float(lo), float(hi))
    for mat in [a, b]:
        for nxt in [a, b]:
            l, h = compare(mat, witness(nxt), witness(mat))
            spread = h / l - 1
            assert spread < Fraction(14, 10**12)
            print("adjacency interval relative width", float(spread))


if __name__ == "__main__":
    main()
