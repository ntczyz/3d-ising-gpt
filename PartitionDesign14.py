"""Check factor witnesses by evaluating the original 16 x 16 determinant."""
from fractions import Fraction
from math import prod
from sympy import Poly, symbols
from PartitionDesign13 import A,B,matrix

CASES=[
    (A,127,[[122,24,20,23,54,52,102,76,46,84,17,30,117,105,108,83,1]]),
    (A,109,[[16,66,1],[38,64,1,1],[38,63,46,2,65,79,26,36,16,16,28,1]]),
    (B,149,[[134,35,127,19,32,100,64,42,128,128,91,22,8,42,6,41,1]]),
    (B,173,[[69,1],[111,44,1],[86,132,24,60,49,19,73,34,147,25,37,51,133,1]])]
def determinant(m,p):
    n=len(m);ans=1
    for j in range(n):
        pivot=next((i for i in range(j,n) if m[i][j]%p),None)
        if pivot is None:return 0
        if pivot!=j:
            m[pivot],m[j]=m[j],m[pivot];ans=-ans
        b=m[j][j]%p;ans=ans*b%p
        for i in range(j+1,n):
            z=m[i][j]*pow(b,-1,p)%p
            m[i][j:]=[(u-z*v)%p for u,v in zip(m[i][j:],m[j][j:])]
    return ans%p
if __name__=='__main__':
    mats={w:matrix(w,Fraction(9,41))[0] for w in (A,B)}
    X=symbols('X')
    for w,p,factors in CASES:
        M=mats[w]
        assert all(Poly.from_list(f[::-1],X,modulus=p).is_irreducible for f in factors)
        assert sum(len(f)-1 for f in factors)==16
        for x in range(17):
            test=[[((x if i==j else 0)-M[i,j])%p for j in range(16)] for i in range(16)]
            target=prod(sum(a*x**k for k,a in enumerate(f)) for f in factors)%p
            assert determinant(test,p)==target
        print("A" if w==A else "B",p,[len(f)-1 for f in factors])
