"""Check exact disjoint tetrahedron-octahedron covers on a shifted cubic lattice."""
from itertools import product
SHIFT=(1,2,4)
def octa(p,r):
    return sum(map(abs,p))<16*r
def tetra(p,r,sign):
    x,y,z=(sign*v for v in p)
    return x+y+z<32*r and x-y-z<0 and -x+y-z<0 and -x-y+z<0
def offset(p,c):
    return tuple(v-16*w for v,w in zip(p,c))
def test(r):
    e=[tuple((t*r if j==i else 0) for j in range(3)) for i in range(3) for t in (-1,1)]
    v=[(0,0,0),(0,r,r),(r,0,r),(r,r,0)]
    counts=[0,0,0]
    for x in product(range(-2*r-1,2*r+2),repeat=3):
        p=tuple(16*a+b for a,b in zip(x,SHIFT))
        oc=sum(octa(offset(p,c),r) for c in e)
        oc+=sum(tetra(tuple(w*t for w,t in zip(p,s)),r,1) for s in product((-1,1),repeat=3))
        assert oc==octa(p,2*r)
        counts[0]+=oc
        for j,sign in enumerate([1,-1]):
            center=(sign*r,)*3
            tc=octa(offset(p,center),r)+sum(tetra(offset(p,tuple(sign*w for w in c)),r,sign) for c in v)
            assert tc==tetra(p,2*r,sign)
            counts[1+j]+=tc
    print(r,counts)
if __name__=='__main__':
    for r in range(1,5):
        test(r)
