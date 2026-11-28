"""All shortest glide windings in the open-ended (111) tube."""
from collections import defaultdict
from fractions import Fraction
from math import comb

def test(m):
    ways={(0,0,0):1}
    for _ in range(2*m):
        out=defaultdict(int)
        for v,n in ways.items():
            for axis in range(3):
                for sign in (-1,1):
                    u=list(v);u[axis]+=sign
                    out[tuple(u)]+=n
        ways=out
    total=0
    for j in range(m):
        for x in range(m):
            y=j-x
            # |b|>=2 is excluded by 2|mb|. The chosen a range contains
            # every |dx|<=2m even for the least representative y-x.
            for b in (-1,0,1):
                for a in range(-4,5):
                    if not (a or b):continue
                    delta=y-x if b%2 else 0
                    dx=m*a+b*(m//2)+delta
                    total+=ways.get((dx,m*b-dx,-m*b),0)
    coeff=Fraction(total,4*m**3)
    assert coeff==Fraction(comb(2*m,m)*(m+2**m),2*m*m)
    return coeff
if __name__=='__main__':
    print([(m,str(test(m))) for m in (2,4,6,8)])
