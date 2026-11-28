"""Exact seed check for the seventh distance difference in Resume86."""
from math import comb
from Cubic85 import axial


if __name__ == "__main__":
    coefficients = (456, 1892, 4128, 5620, 4608, 2080, 400)
    for distance in range(1, 14):
        observed = axial(distance, 6)[-1]
        predicted = sum(c*comb(distance-1, j) for j,c in enumerate(coefficients))
        assert observed == predicted, (distance, observed, predicted)
        print(distance, observed, flush=True)
