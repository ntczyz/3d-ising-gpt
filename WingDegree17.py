"""Reconstruct each 3-chain matrix from lattice coordinates and factor Q mod p."""
from fractions import Fraction
from sympy import Matrix, Poly, symbols
from PartitionDesign16 import A, B, U, make_matrix

def certify(word, primes):
    transfer, _, live = make_matrix(word, U, (0, 1, 2), Fraction(9, 41))
    assert len(live) == 16 and (transfer > 0).all()
    coefficients = Matrix(transfer.tolist()).charpoly().all_coeffs()
    assert coefficients[-8:] == [0] * 8 and coefficients[-9] != 0
    for prime, expected in zip(primes, ([8], [1, 2, 5])):
        polynomial = Poly.from_list(coefficients[:-8], symbols('X'), modulus=prime)
        unit, factors = polynomial.factor_list()
        assert unit == 1 and all(mult == 1 for _, mult in factors)
        assert sorted(f.degree() for f, _ in factors) == expected
        print(prime, expected)
    return coefficients[:-8]

if __name__ == '__main__':
    from pathlib import Path
    source = Path(__file__).with_suffix('.lean').read_text(encoding='utf-8')
    for label, word, primes in [('A', A, (37, 151)), ('B', B, (53, 19))]:
        coeff = certify(word, primes)
        assert 'def coef' + label + ' : Array Int := #[' + ','.join(map(str,coeff)) + ']' in source
