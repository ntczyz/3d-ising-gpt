"""Exact compression to the checkerboard-odd block and Galois cycle data."""
from fractions import Fraction
from sympy import Matrix, Poly, primerange
from Pair32 import reps_orbits, exponent, paired

def new_exponent(x,y):
    a,b = x>>6,y>>6
    return (exponent(x&63,y&63,3)+exponent(a,b,1)
            +(((x>>4)&3)^a).bit_count())

def left_block(q):
    O=reps_orbits(4)
    key={x:k for k,xs in O.items() for x in xs}
    bar={k:key[k^153] for k in O}
    kept=[k for k in O if k<bar[k]]
    assert len(kept)==20
    def h(x):return new_exponent(x,x)
    def a(i):return (-1)**i.bit_count()*q**(5-h(i))
    def m(i,j):return sum(q**new_exponent(x,i) for x in O[j])
    return Matrix([[m(i,j)-m(i,bar[j])/a(j)-a(i)*m(bar[i],j)
                   +a(i)*m(bar[i],bar[j])/a(j) for j in kept] for i in kept])

def witness():
    O=reps_orbits(3)
    assert 16 in O[1]
    return 1,16,new_exponent(1,1),new_exponent(16,16)
if __name__=='__main__':
    print('same old orbit, new total exponents:',witness())
    for x in range(256):
        for y in range(256):
            assert new_exponent(x,y)==exponent(x,y,4)
    B=left_block(Fraction(1,2))*2**18
    f=B.charpoly().as_poly()
    assert f==paired(4)
    for p in (37,41,43):
        fs=Poly(f,modulus=p).factor_list()[1]
        print('p=',p,'factor degrees',[(z.degree(),n) for z,n in fs])

