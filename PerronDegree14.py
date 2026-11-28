"""Independent characteristic polynomials and finite-field factor degrees."""
import warnings
from sympy import Matrix, Poly, symbols
from sympy.utilities.exceptions import SymPyDeprecationWarning
import TripleRibbon13b as r

def degrees(word, p):
    r.prime=p
    # Columns/rows are the 16 even parities at the first odd cut.
    m=Matrix(r.product(word,1,13).tolist())
    cp=Poly(m.charpoly().as_expr(),symbols('lambda'),modulus=p)
    factors=cp.factor_list()[1]
    assert all(k==1 for f,k in factors)
    return sorted(f.degree() for f,k in factors)

if __name__=='__main__':
    warnings.simplefilter("ignore",SymPyDeprecationWarning)
    for w,p,ds in [(r.A,127,[16]),(r.B,149,[16]),(r.A,109,[2,3,11]),(r.B,173,[1,2,13])]:
        got=degrees(w,p)
        assert got==ds
        print(p,got)
