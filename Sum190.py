"""Check the shortest-exit Green-function evaluation using rational arithmetic."""
from fractions import Fraction as F
from math import isqrt,comb
from CheckOrbit190 import save,cubic
from Lens190 import density
from pathlib import Path
import json
def report():
    series=density(3,65)
    coeff=[1]+[series[i][2] for i in range(1,66)]
    old=cubic()[:8]
    assert old==json.loads(Path('SlabLong189.json').read_bytes())['uniform']
    base=json.loads(Path('Cylinder189.json').read_bytes())['independent_tree']
    lb=F(base['lower'],base['denominator'])
    assert lb==F(2945627126629773,10**16)
    def calc(a,t):return sum(c*t**(2*i+1) for i,c in enumerate(a))
    cold=F(109,500)
    z=cold*cold
    M=45; den=10**15
    g=sum(z**r*sum(comb(r,i)**2*comb(2*i,i) for i in range(r+1)) for r in range(M))
    G=g+(9*z)**M/(1-9*z)
    w=isqrt(int((1-4*z)*den**2))
    assert (int(g*den),int(G*den)+1,w,w+1)==(1191465240760353,1191465240760354,
                                    899946665086326,899946665086327)
    def short(b,a):return cold*(5+8/(3*z)*(1-1/b)-4/a-16/(1+a)+4*z/(1-z))
    low=short(F(int(g*den),den),F(w,den))
    high=short(F(int(G*den)+1,den),F(w+1,den))
    assert F(29443745650497,10**14)<low<high<F(29443745650499,10**14)
    direct=calc(coeff,cold)
    direct_max=direct+24*cold*(9*z)**66/(1-9*z)
    assert low<direct<direct_max<high and lb-high>F(12525615798,10**14)
    hot=F(1,10)
    upper=calc(old,hot)+F(26701753,87243750)*(hot/F(594,3125))**17
    residual=upper-calc(coeff[:8],hot)
    assert residual<F(-21,10**6)
    cert=dict(small_t=str(hot),upper_feedback=str(residual),near_t=str(cold),
              lower_green=str(low),upper_green=str(high),lower_cylinder=str(lb),
              lower_sum_1e20=int(direct*10**20),upper_sum_1e20=int(direct_max*10**20)+1,
              lower_feedback=str(lb-high),jets_odd_1_to_15=old,
              feedback_odd_1_to_15=[a-b for a,b in zip(old,coeff)])
    print(cert['lower_sum_1e20'],cert['upper_sum_1e20'])
    save('Sum',cert)
if __name__=='__main__':report()
