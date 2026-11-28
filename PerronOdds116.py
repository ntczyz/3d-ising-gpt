"""Free terminal odds on all backgrounds of a 2 by 3 tube, exact at q=1/2."""
from fractions import Fraction
def moments():
    h,w=2,3
    a=h*w
    pop=int.bit_count
    edges=[(i*w+j,i*w+j+1) for i in range(h) for j in range(w-1)]
    edges += [(j,j+w) for j in range(w)]
    def energy(x):return sum(((x>>i)^(x>>j))&1 for i,j in edges)
    # Multiply each physical bond by a common constant so same spins weigh 2, different 1.
    weights=[2**(len(edges)-energy(x)) for x in range(1<<a)]
    v=weights.copy()
    i,j=0,5
    for layers in range(2,8):
        for k in range(a):
            v=[2*z+v[x^(1<<k)] for x,z in enumerate(v)]
        v=[z*t for z,t in zip(v,weights)]
        ratios=[Fraction(v[x]*v[x|(1<<i)|(1<<j)],v[x|(1<<i)]*v[x|(1<<j)]) for x in range(1<<a) if not ((x>>i|x>>j)&1)]
        ell=Fraction(1,65)
        delta=Fraction(3,4)*ell*(1-ell)
        assert min(ratios)>=1+4*delta**5
        print(layers,len(ratios),float(min(ratios)),float(max(ratios)))
if __name__=='__main__': moments()
