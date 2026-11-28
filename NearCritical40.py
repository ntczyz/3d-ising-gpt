"""Exact finite-depth rational check near the simulation estimate of critical K."""
from fractions import Fraction
from math import gcd
from functools import reduce

def slabs(w, depths, p=41,q=188):
    n=2*w
    length=1<<n
    v=[1]+[0]*(length-1)
    edges=[3<<(2*j) for j in range(w)]+[5<<i for i in range(n-2)]
    vertical=[p**i.bit_count()*q**(n-i.bit_count()) for i in range(length)]
    for h in range(1,max(depths)+1):
        for e in edges:
            v=[q*x+p*v[i^e] for i,x in enumerate(v)]
        v=[x*g for x,g in zip(v,vertical)]
        common=reduce(gcd,v)
        v=[x//common for x in v]
        if h in depths:
            def delta(j):
                s=1<<(2*j)
                return Fraction(v[0]*v[15*s]-v[5*s]*v[10*s]+v[9*s]*v[6*s]-v[3*s]*v[12*s],v[0]**2)
            print(w,h, [format(float(delta(j)-2*delta(0)),'.9g') for j in range(1,w//2)])
if __name__=='__main__':
    for w in (4,5,6):
        slabs(w,{6,10})
