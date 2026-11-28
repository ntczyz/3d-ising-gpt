"""Direct verification of the four-layer planar-correlation formula at uniform real K."""
from fractions import Fraction
from itertools import product


def evaluate():
    # exp K=2, multiply every physical edge weight by 2 to use 4 and 1.
    n=4
    horizontal=[(i,i^j) for i in range(n) for j in (1,2)]
    def layer(s):
        return 4**sum(((s>>a)^(s>>b))&1==0 for a,b in horizontal)
    D=list(map(layer,range(16)))
    raw=0
    for config in product(range(16),repeat=4):
        d=1
        for k,s in enumerate(config):
            d*=D[s]*4**(4-(s^config[(k+1)%4]).bit_count())
        raw+=d
    C=[sum(d*(-1)**((s&mask).bit_count()) for s,d in enumerate(D)) for mask in range(16)]
    even=Fraction(225,32)
    odd=Fraction(255,32)
    terms=[0]*5
    for colors in product(range(3),repeat=n):
        h=sum(1<<i for i,t in enumerate(colors) if t)
        j=sum(1<<i for i,t in enumerate(colors) if t==2)
        M=Fraction(sum(C[s]*C[s^j] for s in range(16) if s&h==s),2**h.bit_count())
        terms[j.bit_count()]+=16**n*even**(h^j).bit_count()*odd**j.bit_count()*M**2
    assert raw==sum(terms) and terms[1]==terms[3]==0 and terms[2]>0
    print("uniform physical check (all edges scaled by 2):",raw)
    print("sum by odd-channel count:",list(map(str,terms)))


if __name__=="__main__": evaluate()
